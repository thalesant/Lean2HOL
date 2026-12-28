"""Exhaust the Boolean instance of Example 7.7. Run with Python 3."""
from itertools import product

def below(v, w):
    return len(v) == len(w) and all(not x or y for x, y in zip(v, w))

def least(f, n):
    v = (False,) * n
    for _ in range(n + 1):
        w = f(*v)
        if w == v:
            return v
        assert below(v, w)
        v = w
    raise AssertionError("Strict ascent exceeds the height of the Boolean cube")

cases = 0
for u, t in product((False, True), repeat=2):
    def earlier(p):
        return least(lambda a, e: (p or e, u and a), 2)

    def second(c, d):
        a, e = earlier(d)
        return a, t or c or e

    c, d = least(second, 2)
    a, e = earlier(d)
    public = (c, d, a, e, e)

    def copies(c, d, a, e, z):
        return a, t or c or e, d or e, u and a, e

    assert least(copies, 5) == public == (t, t, t, u and t, u and t)
    for v in product((False, True), repeat=5):
        if below(copies(*v), v):
            assert below(public, v)
        cases += 1

    # A wrong method using A in place of E must change Wrap when u = 0, t = 1.
    if t and not u:
        assert least(lambda c, d, a, e, z: (*copies(c, d, a, e, z)[:4], a), 5) != public

    for b in (False, True):
        def full(x, c, d, a, e, z):
            return b or c or a or z, a, x or c or e, d or e, u and a, e
        assert least(full, 6)[0] == b
        assert full(t, *public) == (b or t, *public)
print(f"Checked {cases} candidates, original least solutions, and a wrong Wrap target.")
