"""Finite checks of §§3, 6 and 7. Run with Python 3 and assertions enabled."""
from itertools import product


POINT, FALSE, TRUE = "star", "bottom", "top"


def el(code):
    if code == TRUE:
        return {POINT}
    if code == FALSE:
        return set()
    return code[-1]


def abstract(domain, values):
    assert set(values) == el(domain)
    if all(value == POINT for value in values.values()):
        return POINT
    return ("function", domain, frozenset(values.items()))


def apply(function, x):
    if function == POINT:
        return POINT
    assert x in el(function[1])
    return dict(function[2])[x]


def sections(family):
    for values in product(*(el(c) for c in family.values())):
        yield dict(zip(family, values))


def pi(domain, family):
    assert set(family) == el(domain)
    if all(c in (TRUE, FALSE) for c in family.values()):
        return FALSE if FALSE in family.values() else TRUE
    carrier = frozenset(abstract(domain, f) for f in sections(family))
    return ("product", domain, frozenset(family.items()), carrier)


empty = ("empty", frozenset())
unit = ("unit", frozenset(["only"]))
two = ("two", frozenset([0, 1]))
prop = ("U0", frozenset([FALSE, TRUE]))
small = ("U1 sample", frozenset([TRUE, empty, unit, two, prop]))
codes = [TRUE, FALSE, empty, unit, two, prop, small]

# Include mixed families as a stronger test of the section bijection.
# Not every such tuple has a common source classification.
products = answers = 0
for a in [FALSE, TRUE, empty, unit, two, prop]:
    for values in product(codes, repeat=len(el(a))):
        b = dict(zip(el(a), values))
        c = pi(a, b)
        assert (POINT in el(c)) == (c == TRUE)
        assert len(el(c)) == len(list(sections(b)))
        products += 1
        for f in sections(b):
            z = abstract(a, f)
            assert z in el(c)
            assert all(apply(z, x) == f[x] for x in el(a))
            assert abstract(a, {x: apply(z, x) for x in el(a)}) == z
            answers += 1
assert (products, answers) == (114, 266)
print("Dependent products", products, "and sections", answers)

leaf = ("node", "leaf", ())
child = abstract(two, {0: abstract(empty, {}), 1: abstract(unit, {"only": leaf})})
assert child != POINT and apply(child, 0) == POINT
assert apply(apply(child, 1), "only") == leaf
assert abstract(two, {0: abstract(empty, {}), 1: abstract(empty, {})}) == POINT
assert abstract(two, {0: abstract(empty, {}), 1: abstract(unit, {"only": POINT})}) == POINT
assert pi(empty, {}) == TRUE and abstract(empty, {}) == POINT
assert pi(two, {0: empty, 1: unit}) != pi(two, {0: unit, 1: empty})
print("Mixed, empty and proof-valued branches. Distinct empty product codes.")


def below(x, y):
    return len(x) == len(y) and all(not a or b for a, b in zip(x, y))


def least(step, n):
    x = (False,) * n
    for _ in range(n + 1):
        y = step(*x)
        if x == y:
            return x
        assert below(x, y)
        x = y
    raise AssertionError("Strict ascent exceeded the height of the Boolean cube")


# Vacant.lean. Coordinates C, D, Live, Wrap, WrapVac.
# Vac itself contributes no coordinate because its index set is empty.
candidates = 0
for t in (False, True):
    def copies(c, d, live, wrap, wrap_vac):
        return live, t or c, d, live, False

    public = (t, t, t, t, False)
    assert least(copies, 5) == public
    for v in product((False, True), repeat=5):
        candidates += 1
        if below(copies(*v), v):
            assert below(public, v)

    def wrong(c, d, live, wrap, wrap_vac):
        return live, t or c, d, False, False

    if t:
        assert least(wrong, 5) != public

for b in (False, True):
    def joint(t, c, d, live, wrap, wrap_vac):
        return b or c or live or wrap or wrap_vac, live, t or c, d, live, False

    assert least(joint, 6)[0] == b
assert candidates == 64
print("Checked 64 candidate tuples, both original least solutions and rejected a wrong shared component")
