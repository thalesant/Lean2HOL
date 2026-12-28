"""Check agreement of the two LaTeX sources and their quoted HOL conclusions.

Run from any directory with Python 3.10+. With --pdf, also require Poppler.
This is a transcription regression. It does not validate prose semantics.
"""
import argparse
import hashlib
import re
import subprocess
from pathlib import Path
from paper_definitions import appendix

ROOT = Path(__file__).resolve().parents[1]
DOCS = ROOT / "docs"
HANDOFF = ROOT / "Lean-HOL-Light/details"
LONG = DOCS / "Lean-interpretation-preprint.tex"
SHORT = DOCS / "Lean-interpretation.tex"


def read(path):
    return path.read_text(encoding="utf8")


def check(ok, message):
    if not ok:
        raise SystemExit(message)


def shared_notation(text):
    text = re.sub(r"[sS]ource \\S(\d)", r"Section~S\1", text)
    return " ".join(text.split())


def statements(text):
    kinds = ("theorem|lemma|partlemma|auxlemma|proposition|corollary|definition|techdef|"
             "hypothesis|example|arithmetic|setslemma|coding|extraction|replacement")
    blocks = re.findall(r"\\begin\{(" + kinds + r")\}(.*?)\\end\{\1\}", text, re.S)
    return [(kind, shared_notation(body)) for kind, body in blocks]


def proofs(text):
    # The preprint supplies bibliography links within some shared proofs.
    return [shared_notation(re.sub(r"~?\\cite\{[^}]+\}", "", body))
            for body in re.findall(r"\\begin\{proof\}(.*?)\\end\{proof\}", text, re.S)]


def quotation(file, name):
    return read(ROOT / file).split("let " + name + " = prove", 1)[1].split("`", 2)[1]


def check_pdf(path, tex):
    def poppler(*cmd):
        return subprocess.check_output(cmd, encoding="utf8", errors="replace")

    pdf = str(path.with_suffix(".pdf"))
    text = poppler("pdftotext", "-layout", pdf, "-")
    check("??" not in text, f"Unresolved reference in {pdf}")
    links = set(re.findall(r"https://\S+", poppler("pdfinfo", "-url", pdf)))
    expected = set(re.findall(r"\\(?:biblink|href)\{(https://[^}]+)\}", tex))
    if path == LONG:
        for file in ("lean-source-calculus.md", "lean-source-comparison.md"):
            expected.update(re.findall(r"\]\((https://[^)]+)\)", read(HANDOFF / file)))
    check(expected <= links, f"Missing links in {pdf}: {expected - links}")
    for word in ("LH_HISTORY_CONSISTENCY", "LH_SORT_EQ", "LH_QUOT_RECOVER"):
        check(word in text, f"Missing {word} in {pdf}")
    print(f"{path.stem}: {len(links)} PDF URLs, no unresolved references")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pdf", action="store_true", help="inspect the tracked PDF files")
    args = parser.parse_args()
    a, b = read(SHORT), read(LONG)
    source = read(HANDOFF / "lean-source-calculus.md")
    check(hashlib.sha256(source.encode()).hexdigest() ==
          "8b72359202eda2324fb405467dde69c2caddd929094bd2411d8596ffc1783586",
          "Source calculus changed. Review the transcription.")
    first = b.split(r"\partheading{Part I}", 1)[1].split(r"\partheading{Part II}", 1)[0]
    for guard in ("k52", "n2", "n3", "u4", "q1"):
        check(r"\hypertarget{src-guard-" + guard + "}" in first, f"Missing guard {guard}")
    check(len(re.findall(r"^\\\[$", first, re.M)) == source.count("```text") + 1 == 25,
          "Compare source displays and the unrestricted designation counterexample")
    check(first.count(r"\begin{ruleditems}") == 8, "Compare the eight rule tables")
    left, right = statements(a), statements(b)
    for i, (x, y) in enumerate(zip(left, right), 1):
        check(x == y, f"Statement {i} differs: {x[1][:160]} / {y[1][:160]}")
    check(len(left) == len(right) == 54, "Review changed theorem inventory")
    print(f"{len(left)} mathematical statements match in order")
    x, y = proofs(a), proofs(b)
    check(len(x) == len(y) == 47, "Review changed proof inventory")
    for i, (m, n) in enumerate(zip(x, y), 1):
        check(m == n, f"Proof {i} differs: {m[:100]} / {n[:100]}")
    print(f"{len(x)} proof environments match in order")
    check("\n".join(appendix()) in b, "HOL definition appendix differs from the formal sources")
    labels = re.findall(r"\\begin\{(?:" +
                        "|".join(sorted({k for k, _ in right})) +
                        r")\}(?:\[.*?\])?\\label\{([^}]+)\}", b)
    guide = b.split(r"\label{proof-guide}", 1)[1].split(r"\label{definitions-hol}", 1)[0]
    check(len(labels) == len(right) and labels == re.findall(r"^\\ref\{([^}]+)\}", guide, re.M),
          "Review the proof guide against all numbered statements")
    for row in re.findall(r"^\\ref\{.*$", guide, re.M):
        paths = re.findall(r"\\path\{([^}]+\.ml)\}", row)
        content = "\n".join(read(ROOT / "proofs" / name) for name in paths)
        anchors = re.findall(r"\\texttt\{(LH(?:\\_[A-Z0-9]+)+)\}", row)
        check(anchors and all(re.search(r"^let " + a.replace("\\", "") + r"\b", content, re.M)
                              for a in anchors), f"Review HOL anchor or module: {row}")
    print(f"Checked {len(labels)} proof guide rows and the generated definition appendix")
    for path, text in ((SHORT, a), (LONG, b)):
        labels = re.findall(r"\\label\{([^}]+)\}", text)
        refs = set(re.findall(r"\\(?:eqref|ref|pageref)\{([^}]+)\}", text))
        check(len(labels) == len(set(labels)) and refs <= set(labels),
              f"Review duplicate or absent labels in {path.name}: {refs-set(labels)}")
        if args.pdf:
            check_pdf(path, text)
    bib = set(re.findall(r"\\bibitem\{([^}]+)\}", b))
    cites = {k for group in re.findall(r"\\cite(?:\[[^]]+\])?\{([^}]+)\}", b)
             for k in group.split(",")}
    check(bib == cites, f"Review bibliography keys: {bib ^ cites}")
    uniform = quotation("proofs/uniform/soundness.ml", "LH_UNIFORM_SOUND")
    fixed = quotation("proofs/application/size_audit.ml", "LH_FIXED_SOUND")
    compiled = quotation("proofs/compile/validated_claims.ml", "LH_POLY_COMPILE")
    native = quotation("proofs/application/zero_add.ml", "LH_ZERO_ADD_NATIVE")
    consistency = quotation("scripts/check-paper.ml", "LH_HISTORY_CONSISTENCY")
    check(consistency in a and consistency in b, "Consistency conclusion changed")
    check(uniform.splitlines()[1:] == fixed.splitlines()[1:] and
          all(x in b for x in (uniform, fixed.splitlines()[0], compiled, native)),
          "HOL conclusion or fixed-carrier specialization changed")
    names = {s.replace("\\", "") for s in re.findall(r"\b(?:LH|NH|DT|QT)(?:\\_[A-Z0-9]+)+", a+b)}
    files = list((ROOT / "scripts").glob("check-*.ml")) + [
        p for p in (ROOT/"proofs").rglob("*.ml")
        if "checks" not in p.parts and p.name != "replay.ml"]
    available = set().union(*(set(re.findall(r"\b(?:LH|NH|DT|QT)_[A-Z0-9_]+\b", read(f)))
                              for f in files))
    check(names <= available, f"Unknown HOL names: {names-available}")
    print(f"{len(bib)} references cited, {len(names)} HOL names found, HOL quotations match")


if __name__ == "__main__":
    main()
