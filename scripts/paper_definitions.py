"""Print the definition appendix from the local HOL source quotations."""
from pathlib import Path
import re
import textwrap

ROOT = Path(__file__).resolve().parents[1]
GROUPS = [
    ("Written syntax and finite inference", [
        ("syntax/levels", "LEVEL_INDUCT LEVAL LEQUIV"),
        ("syntax/terms", "TERM_INDUCT"),
        ("syntax/entries", "ENTRY_INDUCT"),
        ("source/judgments", "SHAPE_INDUCT VIEW_INDUCT ITEM_INDUCT GOAL_INDUCT CONTEXT_RULE CORE LEGAL"),
        ("source/recursors", "MAJOR_MODE"),
        ("source/head", "DIRECTED EQUATION RULE INFER DERIVES")]),
    ("Transactions and validation", [
        ("source/history", "BODY_INDUCT TX_INDUCT TRANSACTION"),
        ("history/status_bound", "WR_STATUS"),
        ("primitives/catalog", "CATALOG"),
        ("history/written_grants", "WR_STEP WR_ITEMS WR_HISTORY WR_RUN WR_RECORD"),
        ("syntax/parameters", "FS"),
        ("uniform/claims", "CLAIM_AT")]),
    ("Sizes, evaluation and stability", [
        ("coherence", "SIZES"),
        ("semantics/eval", "SYMBOL_INDUCT EVAL"),
        ("semantics/fitting", "FITS"),
        ("semantics/schemes", "MEANING PREMISES FIELD_CONTRACT BLOCK_LAWS PRIMITIVE_LAWS SCHEMES STABLE"),
        ("semantics/signature", "REALIZATION")]),
    ("Observation and restoration", [
        ("nested/records", "NOTE_INDUCT CLEAN ADMISSIBLE"),
        ("nested/observations", "FOLLOW"),
        ("nested/transfer", "PUBLIC_CLOSED"),
        ("nested/declarations", "PRIOR_BLOCKS"),
        ("nested/predicates", "COPY_DATA")]),
    ("The resulting table", [
        ("history/written_postulates", "WR_TABLE WR_TESTS"),
        ("history/fold", "LIVE"),
        ("history/separation", "INTERPRETATION")])]


def appendix():
    for title, parts in GROUPS:
        yield r"\subsection{" + title + "}"
        for module, names in parts:
            stock = module == "coherence"
            file = ("Lean-HOL-Light/details/hol-light/" if stock else "proofs/") + module + ".ml"
            source = (ROOT / file).read_text(encoding="utf8")
            yield r"\par\medskip\noindent\path{" + file + r"}\par\nopagebreak"
            yield r"\begingroup\fontsize{7.7}{9.3}\selectfont\begin{verbatim}"
            for name in names.split():
                key = ("OC_" if stock else "LH_") + name
                body = re.split(r"^let " + key + r"\b", source, maxsplit=1, flags=re.M)[1].split(";;")[0]
                delim = '"' if "define_type" in body else chr(96)
                quote = body.split(delim)[1]
                assert "definition" in body or "define_type" in body, key
                for line in quote.strip().splitlines():
                    yield textwrap.fill(line, width=94, subsequent_indent="      ",
                                        break_long_words=False, break_on_hyphens=False)
            yield "\\end{verbatim}\n\\endgroup"


if __name__ == "__main__":
    print("\n".join(appendix()))
