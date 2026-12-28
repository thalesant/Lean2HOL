"""Finite diagnostics for Stage 14. No typing or HOL proof is inferred."""
from itertools import combinations, product


def require(test, subject):
    if not test:
        raise ValueError(subject)


def subsets(items):
    items = tuple(items)
    for length in range(len(items) + 1):
        for choice in combinations(items, length):
            yield frozenset(choice)


def slots(kind, n):
    return [(kind, i) for i in range(n)]


def check_stacks():
    count = 0
    # Compare the lookup formulas against pushing each binder of the
    # generated row. Use distinct tokens even for the two index lists.
    for p, a, b, h, d in product(range(4), range(1, 4), range(1, 6), range(4), range(5)):
        shared = slots("parameter", p) + slots("motive", a) + slots("method", b)
        fields = slots("field", d)
        stack = list(reversed(shared + slots("index", h) + ["major"]))
        actual = [fields[d-1-i] if i < d else stack[h+1+i-d] for i in range(d+len(shared))]
        expected = []
        for arg in shared + fields:
            expected.insert(0, arg)
        require(actual == expected, ("row", p, a, b, h, d))
        for j in range(b):
            require(stack[h+1+b-1-j] == actual[d+b-1-j] == ("method", j),
                    ("method", p, a, b, h, d, j))
            count += 1
    return count


def evidence(fields):
    return frozenset((i, t) for i, group in enumerate(fields) for t in group)


def check_responses():
    # All fields deliberately have the same ordinary value. Independently
    # vary their evidence, including the empty set and a joint requirement.
    count = 0
    for d in range(4):
        for fields in product(tuple(subsets(("red", "blue"))), repeat=d):
            records = tuple(subsets(evidence(fields)))
            projected = tuple(frozenset(t for u in records for j, t in u if i == j)
                              for i in range(d))
            require(projected == fields, ("selector", fields))
            # A positive finite test fires if all its required facts are
            # present in ONE witness. Check both present and absent facts.
            tests = subsets(evidence([("red", "blue")] * d))
            for needed in tests:
                observed = any(needed <= u for u in records)
                direct = all(t in fields[i] for i, t in needed)
                require(observed == direct, ("response", fields, needed))
                count += 1
    return count


def check_discriminators():
    # D has two indices and a method selecting the second field. The row
    # receives two identical raw field terms with distinct residual evidence.
    x = "P"
    empty, mark = frozenset(), frozenset({"end"})
    inputs = [(x, empty), (x, mark)]
    wrong = dict(inputs)
    require([wrong[t] for t, _ in inputs] != [u for _, u in inputs], "merged occurrences")
    call = ["motive", "select B", "index A", "index B", "major"]
    row = list(reversed(call[:2] + inputs))
    require(row[2] == call[::-1][3] == "select B" and row[0][1] == mark, "D response")
    require(row[1][1] != mark and call[::-1][1] != row[2], "bad slot went undetected")
    # Different observations on the repeated quotient A and R cannot
    # affect which function is applied to the representative.
    for prefix, slot in [(["predicate", "method"], 1), (["target", "method", "proof"], 2)]:
        stack = list(reversed(["A", "R"] + prefix + ["major"]))
        require(stack[slot] == "method" and stack[slot-1] != "method", "quotient slot")
    both = frozenset({(0, "red"), (1, "blue")})
    require(not any(both <= {u} for u in both), "singletons supplied a pair")
    require(both in subsets(both), "joint evidence lost")
    # A numerical major can have an unmasked result and conversely.
    def mask(value, records):
        return empty if value in {"zero", "true"} else records
    require(mask("zero", mark) == empty and mask("type", mark) == mark, "terminal mask")
    require(mask("user node", mark) == mark, "mask by data tag alone")


def check_insertions():
    """Compare lh_insert_prefix lifted through inputs with literal pushes."""
    count = 0
    for p, a, b, d in product(range(4), range(1, 4), range(1, 5), range(1, 6)):
        pars, fields = slots("parameter", p), slots("field", d)
        for k, j in product(range(b), range(d)):
            # At the method there can be up to j previous child hypotheses.
            # At the open row all methods are present and there are no IHs.
            for width, prior in [(a+k, h) for h in range(j+1)] + [(a+b, 0)]:
                for n in range(4):
                    inputs = slots("input", n)
                    source = (pars + fields[:j] + inputs)[::-1]
                    target = (pars + slots("leading", width) + fields
                              + slots("hypothesis", prior) + inputs)[::-1]
                    for index, token in enumerate(source):
                        i = index - n
                        offset = d + prior - j + i + (0 if i < j else width)
                        lookup = index if index < n else n + offset
                        require(target[lookup] == token, (source, target, index, lookup))
                        count += 1
                    require(target[n+d+prior-1-j] == fields[j], "recursive field")
    return count


def check_projections():
    # Distinct full observations with the same lossy projection.
    def distinguish(left, right, projection, use, label):
        require(projection(left) == projection(right) and use(left) != use(right), label)

    # A carrier remembers both nodes. Membership forgets the local ordinal.
    nodes = (("Bool", "profile", 0, ()), ("Bool", "profile", 1, ()))
    methods = ("left", "right")
    distinguish(*nodes, lambda x: x in nodes, lambda x: methods[x[2]], "ordinal")
    # Public node equality drops the profile. Two copies can also have
    # different global methods at exactly the same public ordinal.
    distinguish(nodes[0], ("Bool", "other", 0, ()), lambda x: (x[0], x[2:]),
                lambda x: x, "profile")
    distinguish((0, nodes[0]), (1, nodes[0]), lambda x: x[1],
                lambda x: methods[x[0]], "component")
    # Before designation an ordinary entry reads constructor evidence.
    # Combining that stale mode with the later mask erases both answers.
    def dispatch(node, numerical_mode, masked):
        records = () if masked else (node[2],)
        return methods[node[2]] if numerical_mode else next((methods[j] for j in records), None)

    for node in nodes:
        before = dispatch(node, numerical_mode=False, masked=False)
        stale = dispatch(node, numerical_mode=False, masked=True)
        frozen = dispatch(node, numerical_mode=True, masked=True)
        require(stale is None and before == frozen == methods[node[2]], "late designation")

    # Header readback uses only the tag payload. Change both the descriptor
    # and the entire carrier, including an empty one, without changing it.
    for profile, carrier, j in product(("P", "Q"), ((), nodes), range(len(nodes))):
        payload = ("Bool", profile)
        header = (3, (1, (9, payload), ("descriptor", j), carrier))
        inner = header[1][1]
        require(inner[0] == 9 and inner[1] + (j,) == ("Bool", profile, j), "header label")
    # A descriptor on illegal points cannot be inferred from the public
    # observation. Equality there uses the fallback of the loaded function.
    descriptor = ("old", "new", "outside")
    for domain in subsets(range(len(descriptor))):
        public = tuple(value if i in domain else None for i, value in enumerate(descriptor))
        loaded = tuple(public[i] if i in domain else descriptor[i] for i in range(len(public)))
        require(loaded == descriptor, "loaded descriptor")
        require((public == descriptor) == (len(domain) == len(descriptor)), "off-domain equality")
    # The projections below concern possible argument sets and tables,
    # independent of whether any particular source term denotes them.
    distinguish(("old", "first"), ("old", "second"), lambda t: t[:1],
                lambda t: t[1], "fresh argument at an agreeing extension")
    distinguish((0, 1), (0, 2), lambda pack: pack[:1], lambda pack: pack[1], "pack level")
    distinguish(("same", "opaque A"), ("same", "opaque B"), lambda f: f[0],
                lambda f: f[1], "restriction to supplied arguments")
    # Ground equality at 0 does not preserve written level expressions.
    distinguish(lambda r: 0, lambda r: r, lambda f: f(0), lambda f: f(1), "ground levels")


if __name__ == "__main__":
    methods = check_stacks()
    tests = check_responses()
    check_discriminators()
    check_projections()
    inserted = check_insertions()
    print(f"Passed {methods} method lookups, {inserted} lifted lookups, "
          f"{tests} evidence tests and adverse examples.")
    print("Finite observation diagnostics only. No source admission or HOL result.")
