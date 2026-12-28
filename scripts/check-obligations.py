#!/usr/bin/env python3
"""Check the review inventory. Only the HOL processes check proofs."""
from argparse import ArgumentParser
from dataclasses import dataclass, replace
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
import json
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
PROOFS = ROOT / "proofs"
BOOK = ROOT / "docs/proof-obligations.md"
LOCK = ROOT / "scripts/obligations.lock.json"
APP = "proofs/application/size_audit.ml"
EXAMPLE = "proofs/application/zero_add.ml"
APPLICATION = {"fixed": ("LH_FIXED_SOUND", APP),
               "interpreted": ("LH_ZERO_ADD_HOLDS", EXAMPLE),
               "native": ("LH_ZERO_ADD_NATIVE", EXAMPLE)}
TARGETS = {"history", "generic", "fixed", "interpreted", "native", "polyCompile"}


@dataclass(frozen=True)
class Entry:
    state: str
    needs: tuple
    theorem: str
    claim: str


def require(ok, why):
    if not ok:
        raise ValueError(why)


def parse(text):
    rows = {}
    for line in text.splitlines():
        if not line.startswith("|") or line.startswith(("| ID |", "|---")):
            continue
        parts = [x.strip() for x in line.split("|")[1:-1]]
        require(line.endswith("|") and len(parts) == 5, f"Malformed row {line}")
        key, state, needs, name, claim = parts
        require(key not in rows and re.fullmatch(r"[A-Za-z]\w*", key), f"Bad ID {key}")
        require(state in {"local", "open", "closed"}, f"Bad status for {key}")
        require(re.fullmatch(r"LH_[A-Z0-9_]+", name) and claim, f"Missing contract at {key}")
        deps = () if needs == "-" else tuple(x.strip() for x in needs.split(","))
        require(len(set(deps)) == len(deps), f"Duplicate requirement at {key}")
        rows[key] = Entry(state, deps, name, claim)
    require(len({r.theorem for r in rows.values()}) == len(rows), "Duplicate theorem")
    return rows


# These edges are the interfaces under review. In particular, deleting an
# edge must fail even if there is another path to the same named theorem.
REQUIRED = {
    "coverage": {"proofStatus", "grantScope", "storedSyntax"},
    "matched": {"mixedRows", "origin"},
    "mixedRows": {"mixedPresentation"},
    "connected": {"loadedEq", "repackAll", "positiveSystem", "predicateSystem"},
    "exactOutput": {"terminal", "connected", "packFields", "revealFields"},
    "semanticPeers": {"generated", "exactOutput"},
    "methods": {"comparisonScope", "dataCompatible", "proofCompatible"},
    "shared": {"skeleton", "exactOutput"},
    "group": {"semanticPeers", "temporaryPeers", "supplied"},
    "actions": {"nodeInstall", "semanticPeers"},
    "simpleBlock": {"publish", "restored", "baseExport"},
    "block": {"publish", "simpleBlock", "predicate"},
    "retained": {"invariant", "keepPrefix", "run"},
    "history": {"retained", "coverage"},
    "axioms": {"rawPrefix", "axiomShapes"},
    "generic": {"history", "axioms", "separation", "ceiling", "polySound"},
    "fixed": {"generic"},
    "polyCompile": {"claimList", "listMeaning", "holds"},
    "interpreted": {"holds", "example", "fixed", "retained"},
    "transport": {"retained", "arithmetic"},
    "native": {"interpreted", "transport"},
}

REQUIRED_EARLIER = {
    ("modes", "nodeInstall"), ("frozen", "actions"), ("frozen", "ordinary"),
    ("common", "builtin"), ("pairFields", "predicate"), ("mixedRows", "predicate"),
    ("copies", "predicate"), ("predicate", "predicate"), ("exactOutput", "terminal"),
    ("designation", "constructors"), ("numRec", "semanticPeers"),
    ("numRec", "designation"), ("textKeys", "constructors"), ("quotient", "designation"),
    ("previousUses", "actions"), ("previousUses", "builtin"),
    ("common", "designation"), ("textKeys", "designation"), ("previousUses", "designation"),
}


def prefix_edges(text):
    pairs = []
    for line in text.splitlines():
        if line.startswith("earlier "):
            fields = line.split()
            require(len(fields) == 3, f"Malformed prefix use {line}")
            pairs.append(tuple(fields[1:]))
    require(len(pairs) == len(set(pairs)), "Duplicate prefix use")
    return set(pairs)


def validate(rows, earlier):
    require(TARGETS <= rows.keys(), "Missing release target")
    require(all(rows[k].state != "local" for k in TARGETS), "Conditional target")
    for key, deps in REQUIRED.items():
        require(key in rows and deps.issubset(rows[key].needs), f"Missing interface at {key}")
    require(REQUIRED_EARLIER <= earlier, f"Missing prefix uses {REQUIRED_EARLIER - earlier}")
    done, active, blocked = {}, set(), set()

    def visit(key):
        require(key in rows, f"Unknown requirement {key}")
        require(key not in active, f"Cycle at {key}")
        if key in done:
            return
        active.add(key)
        row = rows[key]
        for dep in row.needs:
            visit(dep)
        if blocked.intersection(row.needs):
            require(row.state != "closed", f"Premature closure at {key}")
            blocked.add(key)
        if row.state == "open":
            blocked.add(key)
        active.remove(key)
        done[key] = {key}.union(*(done[dep] for dep in row.needs))

    visit("native")
    visit("polyCompile")
    unreachable = rows.keys() - (done["native"] | done["polyCompile"])
    require(not unreachable, f"Unreachable rows {sorted(unreachable)}")
    semantic = {"arithmetic", "group", "invariant", "history", "retained", "generic",
                "fixed", "holds", "transport"}
    require(done["example"].isdisjoint(semantic), "Source admission depends on interpretation")
    for key in ("simpleBlock", "publish"):
        require(done[key].isdisjoint({"origin", "copies", "predicate", "invariant"}),
                f"Publication presupposes nested restoration at {key}")
    uses = {k: set() for k in rows}
    for consumer, producer in earlier:
        require({consumer, producer} <= done["invariant"] - {"invariant"},
                f"Prefix use outside preservation {consumer} <- {producer}")
        require(rows[producer].state != "local",
                f"Missing installation proof for {producer}")
        for key in done:
            if consumer in done[key]:
                uses[key].add((consumer, producer))

    # The unlabelled graph is acyclic. For closure only, propagate open
    # premises through earlier-record edges too, including mutual cycles.
    incomplete = blocked.copy()
    while True:
        old = incomplete.copy()
        for key in rows:
            if any(p in old for _, p in uses[key]):
                incomplete.add(key)
        if incomplete == old:
            break
    for key in incomplete:
        require(rows[key].state != "closed", f"Open prefix obligation at {key}")
    return blocked, uses, incomplete


def digest(text):
    return sha256(text.encode("utf-8")).hexdigest()


def inventory(rows):
    driver = (PROOFS / "replay.ml").read_text(encoding="utf8")
    files = re.findall(r'"([\w./-]+\.ml)"', driver)
    require(len(set(files)) == len(files), "Replay loads a file more than once")
    sources, checks, hashes = {}, {}, {}
    project = []
    for index, name in enumerate(files):
        path = (ROOT / "hol-light" if name.startswith("Library/") else PROOFS) / name
        require(path.is_file() and ".." not in path.parts, f"Missing proof file {name}")
        text = path.read_text(encoding="utf8")
        hashes[name] = digest(text)
        if not name.startswith("Library/"):
            project.append((name, text))
        if name.startswith("checks/"):
            for match in re.finditer(r'lh_check\s+"(LH_\w+)"\s+\1\s+`([^`]+)`', text):
                checks.setdefault(match[1], []).append((index, digest(match[2])))
        else:
            for lemma in re.findall(r"^let (LH_\w+) = prove\b", text, re.M):
                sources.setdefault(lemma, []).append(index)
    check_load_order(project)
    anchors = {}
    for key, row in rows.items():
        th = row.theorem
        if key in APPLICATION:
            expected, path = APPLICATION[key]
            require(th == expected and th not in checks and th not in sources,
                    f"Keep {expected} out of the generic theory")
            if row.state == "closed":
                app = (ROOT / path).read_text(encoding="utf8")
                require(app.count(f"let {th} = prove") == 1 and
                        app.count(f'check "{th}" {th}') == 1,
                        f"Missing proof or exact statement audit for {th}")
                anchors[key] = [th, path, path, sha256((ROOT / path).read_bytes()).hexdigest()]
            continue
        if row.state == "open":
            require(th not in checks and th not in sources, f"Reconcile new theorem {th}")
            continue
        require(len(sources.get(th, [])) == 1, f"Missing or duplicate proof of {th}")
        require(len(checks.get(th, [])) == 1, f"Missing or duplicate statement audit for {th}")
        source = sources[th][0]
        audit, fingerprint = checks[th][0]
        require(source < audit, f"Late definition of {th}")
        anchors[key] = [th, files[source], files[audit], fingerprint]
    return {"ledger": digest(BOOK.read_text(encoding="utf8")), "driver": digest(driver),
            "anchors": anchors, "loaded_sources": hashes}


def fingerprint(current):
    # The review graph may be edited independently of a proof run.
    sources = [current["driver"], current["loaded_sources"]]
    return "Replay sources " + digest(json.dumps(sources, sort_keys=True))


def replay(rows, log, current, driver, chain, test):
    lines = log.read_text(encoding="utf8", errors="replace").splitlines()
    hashes = [s for s in lines if s.startswith("Replay sources ")]
    require(len(hashes) == 1, "Expected one generic source fingerprint")
    if chain:
        driver, later = verify_chain(driver, current, chain, hashes[0], test)
    else:
        require(hashes == [fingerprint(current)], "Missing or stale proof source fingerprint")
        later = set()
    require(lines.count("GENERIC | ETA_AX SELECT_AX INFINITY_AX | oc_sizes k is a premise") == 1
            and not any(s.startswith("APPLICATION |") for s in lines),
            "Expected a stock-only replay, separate from the size axiom audit")
    checked = {s[8:] for s in lines if s.startswith("Checked ")}
    missing = {r.theorem for k, r in rows.items() if r.state != "open" and k not in APPLICATION} - checked - later
    require(not missing, f"Missing HOL checks {sorted(missing)}")
    for mark in re.findall(r'print_endline "(PASS stage [^"]+)"', driver):
        require(lines.count(mark) == 1, f"Missing or repeated {mark}")
    require(not any(re.match(r"^(Exception:|Error in included file|Error:)", s) for s in lines),
            "HOL exceptions in log")


def same_generic(saved, current):
    def stock(obj):
        return {k: v for k, v in obj["anchors"].items() if k not in APPLICATION}
    require(fingerprint(saved) == fingerprint(current) and stock(saved) == stock(current)
            and "generic" in stock(saved), "Application needs the locked generic proof first")


def size_inputs(current):
    require(APPLICATION.keys() <= current["anchors"].keys(), "Missing application targets")
    return ["Application inputs", fingerprint(current),
            current["anchors"]["fixed"][3] + "  " + APP,
            current["anchors"]["native"][3] + "  " + EXAMPLE]


def validate_size(lines, current):
    require(lines[-4:] == size_inputs(current), "Stale or incomplete application inputs")
    require(sum(s.startswith("Replay sources ") for s in lines) == 1 and
            sum(s.startswith("APPLICATION |") for s in lines) == 1 and
            sum(s.startswith("SIZE AXIOM |") for s in lines) == 1,
            "Expected one application log")
    require(not any(re.match(r"^\s*(Exception:|Error|Fatal error:)", s) for s in lines),
            "Application exception")
    markers = ["Checked LH_UNIFORM_SOUND", "Checked LH_ZA_NO_POST", "Checked LH_ZERO_ADD_SOURCE",
               "Checked LH_NATIVE_TRANSPORT", "Checked LH_ZA_FROM_TABLE",
               "Checked LEAN_SIZES_AX", "Checked LEAN_SIZES",
               "Checked LEAN_NO_UNIVERSE_SET", "Checked LH_FIXED_SOUND",
               "APPLICATION | ETA_AX SELECT_AX INFINITY_AX LEAN_SIZES_AX | 4 axioms",
               "SIZE AXIOM | ?k:num->lean_carrier->bool. oc_sizes k",
               "FIXED | LH_FIXED_SOUND | closed instance of LH_UNIFORM_SOUND",
               "Checked LH_ZERO_ADD_HOLDS", "Checked LH_ZERO_ADD_NATIVE",
               "COMPILED | LH_ZERO_ADD_HOLDS to LH_ZERO_ADD_NATIVE | 4 axioms"]
    require(all(lines.count(m) == 1 for m in markers) and
            sorted(markers, key=lines.index) == markers, "Missing or disordered size audit")
    if "LIVE | fork of locked stock session" in lines:
        require(lines[0] == "LIVE | fork of locked stock session" and
                lines[-5] == "PARENT | stock axioms and no lean_carrier" and
                not any(s.startswith("GENERIC |") for s in lines),
                "Missing post-fork isolation check")
    else:
        require(lines.count("GENERIC | ETA_AX SELECT_AX INFINITY_AX | oc_sizes k is a premise") == 1,
                "Missing generic part of the separate application replay")


def check_size(log, current, test):
    lines = log.read_text(encoding="utf8", errors="replace").splitlines()
    validate_size(lines, current)
    print("Checked the size instance, interpreted and native theorems and four-axiom audit.")
    if test:
        missing = ["Checked LH_UNIFORM_SOUND", "Checked LH_FIXED_SOUND", "APPLICATION |",
                   "Checked LH_ZERO_ADD_HOLDS", "Checked LH_ZERO_ADD_NATIVE", "COMPILED |",
                   "Checked LH_NATIVE_TRANSPORT", "Checked LH_ZERO_ADD_SOURCE",
                   "SIZE AXIOM |", "Replay sources ", "PARENT |" if lines[0].startswith("LIVE |")
                   else "GENERIC |"]
        bad = [[s for s in lines if not s.startswith(prefix)] for prefix in missing]
        bad.extend([lines[:-1] + ["wrong digest"], ["Exception: failed"] + lines,
                    lines + lines])
        for sample in bad:
            try:
                validate_size(sample, current)
            except ValueError:
                continue
            raise ValueError("Invalid application log was accepted")
        print(f"Rejected {len(bad)} invalid application logs.")


def bindings(ml):
    # define_type binds both induction and recursion in a tuple.
    lhs = re.findall(r'^let[ \t]+\(?[ \t]*(LH_\w+(?:\s*,\s*LH_\w+)*)\b', ml, re.M)
    return set(re.findall(r'\bLH_\w+\b', " ".join(lhs)))

def check_drafts(paths):
    """Protect loaded theorem names before a scratch file reaches HOL."""
    locked = json.loads(LOCK.read_text(encoding="utf8"))["loaded_sources"]
    proposed = set()
    for path in paths:
        names = bindings(path.read_text(encoding="utf8"))
        require(not proposed & names, f"Repeated draft bindings {sorted(proposed & names)}")
        proposed.update(names)
    for name in locked:
        if name.startswith(("Library/", "checks/")):
            continue
        source = (PROOFS / name).read_text(encoding="utf8")
        common = proposed & bindings(source)
        require(not common, f"Draft shadows {sorted(common)} from {name}")
    print(f"Checked {len(proposed)} draft bindings against the locked sources.")


@lru_cache(maxsize=None)
def imported_names(path):
    text = (PROOFS / path).read_text(encoding="utf8")
    if path.startswith("checks/"):
        return set(), re.findall(r'lh_check\s+"(LH_\w+)"\s+\1\s+`([^`]+)`', text)
    return bindings(text), []


def split_driver(driver):
    trailer = 'let () =\n  lh_check_stock ();\n  print_endline "GENERIC |'
    end = driver.rindex(trailer)
    start = driver.rindex("let () =\n  List.iter lh_load", 0, end)
    return driver[:start] + driver[end:], driver[start:end]


def check_load_order(modules):
    """Detect uses of later project ML bindings hidden by a live draft."""
    modules = tuple(modules)
    declared = {}
    uses = []
    for index, (path, ml) in enumerate(modules):
        # Only the ML bindings matter here. Omit comments, strings and HOL terms.
        code = re.sub(r'\(\*.*?\*\)|"(?:\\.|[^"\\])*"|`[^`]*`', " ", ml, flags=re.S)
        # define_type binds the induction and recursion theorems together.
        pattern = r"^let\s+(?:rec\s+)?\(?\s*((?:LH|lh)_\w+(?:\s*,\s*(?:LH|lh)_\w+)*)\b"
        for m in re.finditer(pattern, code, re.M):
            for name in re.findall(r"(?:LH|lh)_\w+", m[1]):
                if name in declared:
                    previous = modules[declared[name][0]][0]
                    raise ValueError(f"{path} shadows {name} from {previous}")
                declared[name] = (index, m.start(1))
        for m in re.finditer(r"\b(?:LH|lh)_\w+\b", code):
            uses.append((m[0], path, (index, m.start())))
    for name, path, position in uses:
        require(name not in declared or declared[name] <= position,
                f"{path} uses {name} before its ML binding")


def increment(saved, current, driver):
    """Identify an append-only extension of the locked HOL driver."""
    parent, delta = split_driver(driver)
    require(digest(parent) == saved["driver"],
            "The locked driver must be unchanged before the new checkpoint")
    old, new = saved["loaded_sources"], current["loaded_sources"]
    added = re.findall(r'"([\w./-]+\.ml)"', delta)
    require(added and set(added) == new.keys() - old.keys() and
            all(new.get(p) == h for p, h in old.items()), "Changed checkpoint prefix")
    require(all(current["anchors"].get(k) == a for k, a in saved["anchors"].items()),
            "Changed checkpoint anchor")
    require(added[-1].startswith("checks/") and
            all(p.startswith(("history/", "uniform/", "compile/", "examples/")) for p in added[:-1]),
            "Expected new project proof modules and one statement audit")
    mark, = re.findall(r'print_endline "(PASS stage [^"]+)"', delta)
    modules = [(p, (PROOFS / p).read_text(encoding="utf8")) for p in added]
    check_load_order(modules)
    source = "\n".join(ml for _, ml in modules[:-1])
    audit = modules[-1][1]
    required = re.findall(r'^let (LH_\w+) = prove\b', source, re.M)
    require(required and sorted(required) == sorted(re.findall(r'lh_check "(LH_\w+)"', audit)),
            "Missing statement audit for a new proof")
    # Check the live bindings actually used by the extension. A scratch
    # binding can shadow the theorem that was previously checked.
    used = set(re.findall(r'\bLH_\w+\b', source))


    local = bindings(source)
    known, imports = set(), []
    for p in sorted(old):
        if p.startswith("Library/"):
            continue
        names, statements = imported_names(p)
        known.update(names)
        for name, stmt in statements:
            if name in used:
                imports.append(f'  lh_check "{name}" {name} `{stmt}`;')
    require(not known.intersection(local), "New binding shadows a locked result")
    require(not (used - known - local), f"Unknown project dependencies {used - known - local}")
    begin = "Increment from " + fingerprint(saved)
    finish = "Increment to " + fingerprint(current)
    # Reuse exact files already loaded in this live session on a retry.
    delta = delta.replace("  List.iter lh_load\n", '  List.iter (fun name -> needs (Filename.concat (Filename.dirname project_root) ("proofs/" ^ name)))\n', 1)
    program = '\n'.join([
        'let () =', '  if not !use_file_raise_failure then failwith "Use the handoff launcher";',
        '  lh_check_stock ();', f'  print_endline "{begin}";', *imports, '  ();;', delta,
        f'let () = lh_check_stock (); print_endline "{finish}";;', ''])
    return program, begin, finish, mark, required


def check_increment(log, plan):
    require((ROOT / ".local/next-checkpoint.ml").read_text(encoding="utf8") == plan[0],
            "Prepared checkpoint does not match the current files")
    validate_increment(log.read_text(encoding="utf8", errors="replace").splitlines(), plan)
    print(f"Checked {len(plan[-1])} new proofs against a locked prefix")


def validate_increment(lines, plan):
    program, begin, finish, mark, required = plan
    require([s for s in lines if s.startswith(("Increment ", "PASS stage "))] ==
            [begin, mark, finish], "Wrong parent or incomplete checkpoint")
    require(not any(re.match(r"^(Exception:|Error|APPLICATION |GENERIC )", s) for s in lines),
            "HOL error or unrelated log")
    checked = [s[8:] for s in lines[lines.index(begin):lines.index(mark)] if s.startswith("Checked ")]
    imports = re.findall(r'lh_check "(LH_\w+)"', program)
    require(checked == imports + required, "Incomplete or out-of-order HOL audit")


def test_increment(lines, plan):
    _, begin, finish, mark, _ = plan
    checks = [i for i, s in enumerate(lines) if s.startswith("Checked ")]
    changed = lines.copy()
    changed[checks[-1]] = "Checked LH_UNEXPECTED"
    bad = [changed, lines + [finish], lines + ["Exception: failed"],
           lines + ["APPLICATION | mixed theory"]]
    for s in (begin, finish, mark, lines[checks[0]]):
        bad.append([line for line in lines if line != s])
    for sample in bad:
        try:
            validate_increment(sample, plan)
        except ValueError:
            continue
        raise ValueError("Invalid incremental log was accepted")
    return len(bad)


def verify_chain(driver, current, directory, base_hash, test):
    """Undo one append at a time and check both boundaries and all statements.

    The cumulative transcript must match the exact driver and file hashes
    remaining after removal of the verified suffix. No change to a file in
    that prefix can be certified by adding a new checkpoint.
    """
    count, rejected, later = 0, 0, set()
    while fingerprint(current) != base_hash:
        parent, delta = split_driver(driver)
        mark = re.search(r'print_endline "PASS stage \d+ (\w+) \|', delta)
        require(mark, "Cumulative replay is not an ancestor of the current driver")
        paths = set(re.findall(r'"([\w./-]+\.ml)"', parent))
        prior = {"driver": digest(parent),
                 "loaded_sources": {p: h for p, h in current["loaded_sources"].items() if p in paths},
                 "anchors": {k: a for k, a in current["anchors"].items() if a[1] in paths}}
        plan = increment(prior, current, driver)
        log = directory / ("checkpoint-" + mark[1] + ".log")
        lines = log.read_text(encoding="utf8", errors="replace").splitlines()
        validate_increment(lines, plan)
        if test:
            rejected += test_increment(lines, plan)
        require(later.isdisjoint(plan[-1]), "Repeated checkpoint result")
        later.update(plan[-1])
        driver, current = parent, prior
        count += 1
    print(f"Verified {count} append-only checkpoints with {len(later)} new proofs.")
    if test:
        print(f"Rejected {rejected} invalid checkpoint logs.")
    return driver, later


def self_test(rows, earlier):
    count = 0
    example = [("definition", "let LH_TEST_A = TRUTH;;"),
               ("use", "let lh_test_b = CONJ LH_TEST_A TRUTH;;")]
    check_load_order(example)
    try:
        check_load_order(reversed(example))
    except ValueError:
        pass
    else:
        raise ValueError("Missed an ML forward reference")
    pair = [("datatype", "let LH_TEST_I,LH_TEST_R = define_type xyz;;"),
            ("recursion", "let LH_TEST_USE = f LH_TEST_R;;")]
    check_load_order(pair)
    try:
        check_load_order(pair + [("other", "let LH_TEST_R = TRUTH;;")])
    except ValueError:
        pass
    else:
        raise ValueError("Missed a shadowed ML recursion theorem")

    def reject(mutated, edges=earlier):
        nonlocal count
        try:
            validate(mutated, edges)
        except ValueError:
            count += 1
            return
        raise ValueError("Invalid review graph was accepted")

    reject({k: v for k, v in rows.items() if k != "generic"})
    reject(dict(rows, scan=replace(rows["scan"], needs=("origin",))))
    reject(dict(rows, origin=replace(rows["origin"], needs=("ghostRow",))))
    reject(dict(rows, history=replace(rows["history"], state="local")))
    reject(dict(rows, orphan=Entry("open", (), "LH_ORPHAN", "Disconnected")))
    reject(dict(rows, origin=replace(rows["origin"], state="open"),
                copies=replace(rows["copies"], state="closed")))
    reject(rows, earlier - {("modes", "nodeInstall")})
    reject(rows, earlier | {("modes", "history")})
    reject(dict(rows, example=replace(rows["example"], needs=("arithmetic",))))
    reject(dict(rows, publish=replace(rows["publish"], needs=("actions", "predicate"))))
    for key, dep in (("polyCompile", "claimList"), ("transport", "retained"), ("block", "predicate"),
                     ("actions", "semanticPeers"), ("history", "coverage")):
        reject(dict(rows, **{key: replace(rows[key], needs=tuple(
            x for x in rows[key].needs if x != dep))}))
    # Isolate the induction edge. Even with every ordinary dependency
    # discharged, an outstanding earlier use must block a closure claim.
    sample = {k: replace(v, state="open" if v.state != "local" else "local")
              for k, v in rows.items()}
    sample["modes"] = replace(sample["modes"], needs=(), state="closed")
    # Preserve reachability of all old premises via another consumer.
    sample["responses"] = replace(sample["responses"],
                                   needs=rows["responses"].needs + rows["modes"].needs)
    validate(dict(sample, modes=replace(sample["modes"], state="open")), earlier)
    reject(sample)
    print(f"Rejected {count} invalid review graphs.")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--fingerprint", action="store_true",
                        help="Print the replay driver and loaded sources digest only.")
    parser.add_argument("--log", type=Path)
    parser.add_argument("--chain", type=Path,
                        help="Directory of incremental logs extending the cumulative --log")
    parser.add_argument("--size-log", type=Path, help="Separate application audit")
    parser.add_argument("--application-inputs", action="store_true",
                        help="Verify the generic lock and print the two application inputs")
    parser.add_argument("--ready", action="store_true")
    parser.add_argument("--release", action="store_true")
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--write-lock", action="store_true",
                        help="Record reviewed changes. Requires a matching replay log.")
    parser.add_argument("--incremental", action="store_true",
                        help="Prepare an append-only live HOL check or validate its --log.")
    parser.add_argument("--draft", nargs="+", type=Path,
                        help="Check scratch ML names before using the live session.")
    args = parser.parse_args()
    if args.chain:
        require(args.log and not (args.incremental or args.fingerprint),
                "Chain review requires a cumulative --log")
    if args.draft:
        require(not any(v for k, v in vars(args).items() if k != "draft"),
                "Use --draft alone")
        check_drafts(args.draft)
        return
    book = BOOK.read_text(encoding="utf8")
    rows, earlier = parse(book), prefix_edges(book)
    blocked, uses, incomplete = validate(rows, earlier)
    current = inventory(rows)
    if args.application_inputs:
        require(not any(v for k, v in vars(args).items() if k != "application_inputs"),
                "Use --application-inputs alone")
        same_generic(json.loads(LOCK.read_text(encoding="utf8")), current)
        print(*size_inputs(current), sep="\n")
        return
    if args.fingerprint:
        require(not args.incremental, "Use --fingerprint alone")
        require(not (args.log or args.size_log or args.write_lock or args.release or args.ready or args.self_test),
                "Use --fingerprint alone")
        print(fingerprint(current))
        return
    driver = (PROOFS / "replay.ml").read_text(encoding="utf8")
    if args.incremental:
        require(not args.release, "Incremental review only")
        plan = increment(json.loads(LOCK.read_text(encoding="utf8")), current, driver)
        if not args.log:
            require(not args.write_lock, "First load the checkpoint in the live HOL session")
            path = ROOT / ".local/next-checkpoint.ml"
            path.parent.mkdir(exist_ok=True)
            path.write_text(plan[0], encoding="utf8")
            print(f"Prepared {path} for the live stock session")
            return
        check_increment(args.log, plan)
    elif args.log:
        replay(rows, args.log, current, driver, args.chain, args.self_test)
    if args.size_log:
        require(not args.incremental, "Audit the application separately from stock increments")
        check_size(args.size_log, current, args.self_test)
    if args.write_lock:
        require((args.log or args.size_log) and not args.release,
                "Review a matching log before refreshing")
        old = json.loads(LOCK.read_text(encoding="utf8"))
        if args.chain:
            require(old["ledger"] == current["ledger"] and old["anchors"] == current["anchors"],
                    "Chain maintenance can only refresh sources under unchanged contracts")
        if not args.log:
            same_generic(old, current)
        if any(old["anchors"].get(k) != current["anchors"].get(k) for k in APPLICATION):
            require(args.size_log, "Changed application theorems require the separate log")
        LOCK.write_text(json.dumps(current, sort_keys=True, indent=2) + "\n", encoding="utf8")
    saved = json.loads(LOCK.read_text(encoding="utf8"))
    if saved != current:
        changed = [k for k in current if current[k] != saved.get(k)]
        old = saved.get("loaded_sources", {})
        new = current["loaded_sources"]
        paths = sorted(k for k in old.keys() | new.keys() if old.get(k) != new.get(k))
        raise ValueError(f"Review changes in {changed} and {paths}")
    if args.self_test:
        self_test(rows, earlier)
    opens = [k for k, r in rows.items() if r.state == "open"]
    print(f"{len(rows)} contracts, {len(current['anchors'])} audited anchors, "
          f"{len(opens)} open obligations. {'Log checked.' if args.log or args.size_log else 'Static check only.'}")
    if args.ready:
        for key in opens:
            if not blocked.intersection(rows[key].needs):
                pending = sorted({p for _, p in uses[key] if p in incomplete})
                label = "requires earlier " + ", ".join(pending) if pending else "local proof"
                print(f"  {key} [{label}]  {rows[key].claim}")
    if args.release:
        require(not opens, "Unfinished obligations " + ", ".join(opens))
        require(args.log, "Missing generic replay")
        require(args.size_log, "Missing independent application replay of LH_FIXED_SOUND")
        print("Both replay logs checked.")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError) as error:
        print(f"Review failed. {error}", file=sys.stderr)
        sys.exit(1)
