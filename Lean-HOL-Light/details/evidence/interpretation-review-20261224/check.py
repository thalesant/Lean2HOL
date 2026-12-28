"""Finite regressions for §§2, 3, 6 and 7. Run without Python -O."""
from itertools import product
from functools import cache


def graphs(domain, fibres):
    return {("Fn", domain, tuple(zip(domain, vals)))
            for vals in product(*(fibres[x] for x in domain))}


def compare_products():
    domains = [(1,), (1, 2), (3,)]
    sets = [set(), {"*"}, {0}, {1}, {0, 1}, {1, 2}]
    cases = []
    for domain in domains:
        for alternatives in product(sets, repeat=len(domain)):
            if all(x == {"*"} for x in alternatives):
                continue
            fibres = dict(zip(domain, alternatives))
            cases.append((domain, fibres, graphs(domain, fibres)))
    count = 0
    for d, f, left in cases:
        for e, g, right in cases:
            assert bool(left & right) == (d == e and all(f[x] & g[x] for x in d))
            count += 1
    # T1, T2 both yield top. Each positive sort also has its own sort code.
    # Only the fragment needed to witness the intersection is displayed.
    nat = (0, 1, 2)
    l = graphs(nat, {x: {"top", "U0"} for x in nat})
    r = graphs(nat, {x: {"top", "U1"} for x in nat})
    assert l != r and l & r == {("Fn", nat, tuple((x, "top") for x in nat))}
    assert (l & r).isdisjoint({"*", "top", "bottom"})
    print(f"{count} pairs of product carriers. Rejected disjointness modulo the three exceptions.")


# A profile is computed on the *original* declaration identity,
# the visible indices and the first fields of the constructors.
# Compare recursion on the written expansion with an independent
# description of the public interpretation of List.
@cache
def observed(name, n):
    bare, index, heads = schema[name]
    base = bare, index
    if not n:
        return base
    return base, tuple(None if x is None else (schema[x][0], observed(x, n-1))
                       for x in heads)


@cache
def prior_list(depth, element):
    base = "List", ()
    if depth == 0:
        return base
    return base, (None, (schema[element][0], observed(element, depth-1)))


schema = {"Nat": ("Nat", (), (None, "Nat")), "Bool": ("Bool", (), (None, None)),
          "Tree": ("Tree", (), (None, "List Tree")),
          "List Tree": ("List", (), (None, "Tree")),
          "Ix0": ("Ix", (0,), ()), "Ix1": ("Ix", (1,), ()),
          "Phantom Nat": ("Phantom", (), (None,)),
          "Phantom Bool": ("Phantom", (), (None,))}


def check_labels():
    for depth in range(20):
        assert observed("List Tree", depth) == prior_list(depth, "Tree")
    for a, b in [("Nat", "Bool"), ("Ix0", "Ix1")]:
        for depth in range(1, 13):
            a, b = "List "+a, "List "+b
            schema[a], schema[b] = ("List", (), (None, a[5:])), ("List", (), (None, b[5:]))
            assert observed(a, depth-1) == observed(b, depth-1)
            assert observed(a, depth) != observed(b, depth)
            assert observed(a, depth) == prior_list(depth, a[5:])
            assert observed(b, depth) == prior_list(depth, b[5:])
    for n in range(20):
        assert observed("Phantom Nat", n) == observed("Phantom Bool", n)
    schema["wrong"] = "temporary copy", (), (None, "Tree")
    assert observed("wrong", 1) != prior_list(1, "Tree")
    print("20 stages for Tree and List Tree. Separated 12 nested list layers for two pairs.")
    print("Rejected a private label. Unused phantom parameters correctly share observations.")


def check_branches():
    # A field with two inputs. The second input set depends on the first.
    for sizes in product(range(4), repeat=3):
        branches = [list(range(k)) for k in sizes]
        carriers = ["Prod" if row else "top" for row in branches]
        product_code = "top" if set(carriers) == {"top"} else "Prod"
        complete = [(i, j) for i, row in enumerate(branches) for j in row]
        assert (product_code == "top") == (not complete)
    print("64 dependent domains, including partially and entirely empty input trees.")


if __name__ == "__main__":
    compare_products()
    check_labels()
    check_branches()
