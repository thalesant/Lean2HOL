"""Finite regressions for §§7 and 8. Run with Python 3 and assertions enabled."""
from itertools import product, combinations
from math import gcd
from operator import and_, or_, xor


def subsets(xs):
    for n in range(len(xs) + 1):
        for ss in combinations(xs, n):
            yield frozenset(ss)


def table(inputs, action):
    return frozenset(
        ("call", a, f, t)
        for a, evidence in inputs
        for f in subsets(evidence)
        for t in action(a, f)
    )


def apply(s, a, evidence):
    return frozenset(t for _, b, f, t in s if a == b and f <= evidence)


def node(c, fields):
    choices = ([(v, f) for f in subsets(ts)] for v, ts in fields)
    return frozenset(("con", c, facts) for facts in product(*choices))


def project(nodes, n):
    return frozenset(t for _, _, fields in nodes for t in fields[n][1])


def clean(t):
    if t[0] == "call":
        return not all(map(clean, t[2])) or clean(t[3])
    if t[0] == "con":
        return all(all(map(clean, ts)) for _, ts in t[2])
    if t[0] == "body":
        return clean(t[2])
    if t[0] == "dom":
        return True
    assert t[0] == "end"
    return False


# Same proposition code, same proof point, two distinct occurrences.
marks = frozenset([("end", "left", (2,)), ("end", "right", (2,))])
empty = frozenset()
identity = table([("top", marks)], lambda _, s: s)
assert all(map(clean, identity))
assert not all(map(clean, marks))
assert not apply(identity, "top", empty)
assert apply(identity, "top", marks) == marks
assert apply(identity, "bottom", marks) == empty
assert not clean(("call", "top", empty, next(iter(marks))))
# Losing the field of a proof loses the mark delivered by the constructor row.
for s in subsets(marks):
    constructor = node("Tag.mk", [("top", s)])
    assert project(constructor, 0) == s
    if s:
        assert project(empty, 0) != s

# Direct and projection-based contraction, testing duplication and joint demand.
for a, b in product(subsets(marks), repeat=2):
    record = node("Pair.mk", [("top", a), ("top", b)])
    assert project(record, 0) == a and project(record, 1) == b
    method = lambda u, v: (u & v) | apply(identity, "top", u)
    direct = frozenset(
        t for _, _, fields in record
        for t in method(fields[0][1], fields[1][1])
    )
    assert direct == method(project(record, 0), project(record, 1))
print("Finite tables, clean calls, proof fields and 16 pairs of record arguments passed.")


def division(x, y):
    if not y:
        return 0, x
    # Iterate the simultaneous equations at increasing bounds.
    previous = []
    for k in range(x + 1):
        current = []
        for u in range(k + 1):
            if u < y:
                current.append((0, u))
            else:
                q, r = previous[u - y]
                current.append((q + 1, r))
        previous = current
    return previous[x]


def div(x, y):
    return division(x, y)[0]


def mod(x, y):
    if not x:
        return 0
    return division(x, y)[1] if y <= x else x


def measured(step, x, y):
    def go(k, a, b):
        assert a < k
        return step(a, b, lambda i, j: go(k - 1, i, j))
    return go(x + 1, x, y)


def binary(op):
    def step(x, y, call):
        if x == 0:
            return y if op(0, 1) else 0
        if y == 0:
            return x if op(1, 0) else 0
        r = call(div(x, 2), div(y, 2))
        return 2 * r + op(mod(x, 2), mod(y, 2))
    return step


pairs = 0
for x, y in product(range(32), repeat=2):
    add, sub, mul, power, left, right = x, x, 0, 1, x, x
    for _ in range(y):
        add += 1
        sub = sub - 1 if sub else 0
        mul += x
        power *= x
        left *= 2
        right = div(right, 2)
    assert (add, sub, mul, power) == (x + y, max(x - y, 0), x * y, x**y)
    assert (left, right) == (x << y, x >> y)
    a, b = x, y
    while a and b:
        a, b = a - 1, b - 1
    assert ((not a and not b), not a) == (x == y, x <= y)
    assert (div(x, y), mod(x, y)) == (divmod(x, y) if y else (0, x))
    step = lambda m, n, call: n if m == 0 else call(mod(n, m), m)
    assert measured(step, x, y) == gcd(x, y)
    for op in [and_, or_, xor]:
        assert measured(binary(op), x, y) == op(x, y)
    pairs += 1
# Deliberately incompatible transparent definition, even at the right arity.
wrong = lambda x, y: 0
assert wrong(1, 0) != 1
print("14 arithmetic operations on", pairs, "pairs passed. Rejected the zero implementation of addition.")
