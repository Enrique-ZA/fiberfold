"""Draft.md -> Rxiv-Maker manuscript (MANUSCRIPT/00_CONFIG.yml, 01_MAIN.md) and single-column template.

Run from FiberFold directory:
    /home/enrique/Claue/Papers/arxiv/AI/.venv-rxiv/bin/python scripts/prepare_manuscript.py
"""
from pathlib import Path
import json
import re
import yaml

ROOT = Path(__file__).resolve().parents[1]
MAN = ROOT / "MANUSCRIPT"
MAN.mkdir(parents=True, exist_ok=True)
SRC_PATH = ROOT / "Draft.md"
SRC = SRC_PATH.read_text(encoding="utf-8")
assert SRC.startswith("---\n"), f"{SRC_PATH.name} must open with YAML front matter"
_, FRONT, AFTER = SRC.split("---\n", 2)
META = yaml.safe_load(FRONT)
TITLE = META["title"]
AUTHOR = META["author"]
EMAIL = META["email"]
DATE = str(META.get("date", "December 2026"))
SHORT = "Nested Cellular Automata \\& Pure-Integer FiberFold Simulation"

head, rest = AFTER.split("\n## Abstract\n", 1)
abstract, rest = rest.split("\n---\n", 1)
body, refs = rest.split("\n## References\n", 1)
assert body.lstrip().startswith("## 1."), body[:80]

UNITS = r"MiB|GiB|KiB|KB|MB|GB|TB|ms|s|pp|Å|A|uM|mM|nM|cm/s|ug/mL|days|min|h|B/s|B|M|K|k|ep|res|folds|PDBs|QNeurons|QNeuron"
SYM = [("->", "$\\rightarrow$"), (">=", "$\\geq$"), ("<=", "$\\leq$"), ("~", "$\\sim$")]


def is_quantity(s):
    if not re.search(r"\d", s) or "\\" in s or "_" in s or "0x" in s or "$" in s or ".." in s:
        return False
    if re.fullmatch(r"(?:1YRF|1L2Y|2F21|2BEG|80S|26S|2D|3D|Hsp70|GroEL|GroES|OCT4|BCL2|BaCl2|Abeta|v\d+)", s):
        return False
    rest_s = re.sub(r"(?<=\d)x\b", "", s)
    rest_s = re.sub(r"(?:\b|(?<=\d))(?:%s)\b" % UNITS, "", rest_s)
    return not re.search(r"[A-Za-z]", rest_s)


def quantity(s):
    s = re.sub(r"(\d+|\([\d/]+\))\^(-?\d+)", r"$\1^{\2}$", s)
    s = re.sub(r"(?<=\d)x\b", "$\\\\times$", s)
    for a, b in SYM:
        s = s.replace(a, b)
    return s


CODE, CODE_SRC = {}, {}
ESC = {
    "\\": "\\textbackslash{}", "{": "\\textbraceleft{}", "}": "\\textbraceright{}",
    "_": "\\_\\allowbreak{}", "&": "\\&", "#": "\\#", "%": "\\%", "$": "\\$",
    "^": "\\textasciicircum{}", "~": "\\textasciitilde{}",
    "/": "/\\allowbreak{}", ".": ".\\allowbreak{}", "-": "-\\allowbreak{}",
}


def code_tex(s):
    tex = "".join(ESC.get(ch, ch) for ch in s)
    tex = re.sub(r"(?<=[a-z])(?=[A-Z])", r"\\allowbreak{}", tex)
    tex = "\\texttt{" + tex + "}"
    key = f"CODEPH{len(CODE):05d}X"
    CODE[key] = tex
    CODE_SRC[key] = s
    return key


def span(s):
    return quantity(s) if is_quantity(s) else code_tex(s)


def code_spans(text):
    return re.sub(r"`([^`\n]+)`", lambda m: span(m.group(1)), text)


BLOCKS = {}


def fenced(m):
    indent, code = m.group(1), m.group(2)
    code = "\n".join(l[len(indent):] if l.startswith(indent) else l for l in code.rstrip("\n").split("\n"))
    key = f"CODEBLOCKPH{len(BLOCKS):03d}X"
    BLOCKS[key] = code
    return f"{indent}{key}"


def restore_code(text, raw):
    return re.sub(r"CODEPH\d{5}X", lambda m: CODE[m.group(0)] if raw else "{{tex:" + CODE[m.group(0)] + "}}", text)


# Protect blockquotes cleanly before figure/table/code-span passes
def convert_blockquotes(text):
    lines = text.splitlines()
    out = []
    in_quote = False
    for line in lines:
        if line.startswith("> "):
            if not in_quote:
                out.append("QUOTEBEGINPH")
                in_quote = True
            inner = line[2:]
            out.append(inner)
        elif line == ">":
            if not in_quote:
                out.append("QUOTEBEGINPH")
                in_quote = True
            out.append("")
        else:
            if in_quote:
                out.append("QUOTEENDPH")
                in_quote = False
            out.append(line)
    if in_quote:
        out.append("QUOTEENDPH")
    return "\n".join(out)


body = convert_blockquotes(body)


def image(m):
    name, num, cap = m.group(1), m.group(2), m.group(3)
    return f"![](FIGURES/{name}.pdf)\n{{#fig:{name} width=\"\\textwidth\" tex_position=\"htbp\"}} {cap}\n"


body, nimg = re.subn(
    r"^!\[\]\(MANUSCRIPT/FIGURES/([\w-]+)\.pdf\)\n\*Figure (\d+): ([^\n]*)\*[ \t]*$",
    image, body, flags=re.M
)
assert nimg >= 1, nimg
numbers = [int(x) for x in re.findall(r"^\*Figure (\d+):", SRC, re.M)]
assert numbers == sorted(numbers) == list(range(1, len(numbers) + 1)), f"Bad Figure numbering: {numbers}"

body = re.sub(r"(?m)^---\s*$", "", body)

ARROWS = {"<->": "$\\leftrightarrow$", "->": "$\\rightarrow$", ">=": "$\\geq$", "<=": "$\\leq$"}
PROTECT = r"(`[^`\n]+`|\$\$.*?\$\$|(?<!\\)\$[^$\n]+\$|^#+ |QUOTEBEGINPH|QUOTEENDPH)"


def escape_prose(text):
    def fix(m):
        if m.group(1):
            return m.group(1)
        tok = m.group(0)
        if tok == "&":
            return "\\&"
        if tok == "#":
            return "\\#"
        if tok in ARROWS:
            return ARROWS[tok]
        return "[" + code_tex(tok[1:-1]) + "]"
    return re.sub(
        PROTECT + r"|&|#|<->|->|>=|<=|\[[\w./\-]*_[\w./\-]*\]|\[[\w./\-]+\.(?:lean|py|json|gd|pdb|c|md|sh|pdf)\]",
        fix, text, flags=re.S | re.M
    )


from rxiv_maker.converters.md2tex import convert_markdown_to_latex


def cell_tex(s):
    return restore_code(convert_markdown_to_latex(s.strip()).strip(), raw=True)


def table_tex(rows, n, caption):
    cells = [[cell_tex(c) for c in r] for r in rows]
    k = len(cells[0])
    size = "\\small" if k <= 3 else "\\footnotesize" if k <= 6 else "\\scriptsize"
    pt = {"\\small": 9.0, "\\footnotesize": 8.0, "\\scriptsize": 7.0}[size]

    def words(c):
        c = re.sub(r"CODEPH\d{5}X", lambda m: " ".join(re.split(r"[_/.\-]|(?<=[a-z])(?=[A-Z])", CODE_SRC[m.group(0)])), c)
        return re.sub(r"\$[^$]*\$|[*`]", " ", c).split() or [""]

    need = [max(0.56 * pt * len(w) for r in rows for w in words(r[j])) + 2 for j in range(k)]
    lens = [max(8, min(160, sum(len(r[j]) for r in rows) / len(rows))) for j in range(k)]
    avail = 503.0 - 2 * 3 * k
    spare = max(0.0, avail - sum(need))
    width = [need[j] + spare * lens[j] / sum(lens) for j in range(k)]
    scale = min(1.0, avail / sum(width)) * 0.998
    spec = "".join(
        f">{{\\raggedright\\arraybackslash\\hspace{{0pt}}}}p{{{w * scale / avail:.4f}\\dimexpr\\linewidth-{2 * k}\\tabcolsep\\relax}}"
        for w in width
    )
    out = [
        "{" + size + "\\setlength{\\tabcolsep}{3pt}\\renewcommand{\\arraystretch}{1.15}",
        "\\begin{longtable}{" + spec + "}",
        "\\caption{" + cell_tex(caption) + "}\\label{table:t" + str(n) + "}\\\\",
        "\\toprule",
        " & ".join("\\textbf{" + c + "}" if not c.startswith("\\textbf") else c for c in cells[0]) + " \\\\",
        "\\midrule\\endfirsthead",
        "\\multicolumn{" + str(k) + "}{l}{\\textit{Table " + str(n) + " (continued)}}\\\\\\toprule",
        " & ".join("\\textbf{" + c + "}" if not c.startswith("\\textbf") else c for c in cells[0]) + " \\\\",
        "\\midrule\\endhead",
        "\\bottomrule\\endlastfoot",
    ]
    out += [" & ".join(r) + " \\\\[2pt]" for r in cells[1:]]
    out += ["\\end{longtable}}"]
    return "{{tex:\n" + "\n".join(out) + "\n}}"


def split_row(line):
    return [c for c in re.split(r"(?<!\\)\|", line.strip())[1:-1]]


def tables(text):
    pat = re.compile(r"((?:^\|[^\n]*\|[ \t]*\n)+)\n?^\*Table (\d+): ([^\n]*)\*[ \t]*$", re.M)

    def conv(m):
        rows = [split_row(l) for l in m.group(1).strip().splitlines()]
        rows = [r for r in rows if not all(re.fullmatch(r"\s*:?-{3,}:?\s*", c) for c in r)]
        assert len({len(r) for r in rows}) == 1, (m.group(2), [len(r) for r in rows])
        return table_tex(rows, int(m.group(2)), m.group(3))

    return pat.subn(conv, text)


body, nblk = re.subn(r"^([ \t]*)```(?:python|c|bash|lean|text)?\n(.*?)^[ \t]*```[ \t]*$", fenced, body, flags=re.S | re.M)
assert "```" not in body, "unhandled fenced block"

lines = body.split("\n")
for i, l in enumerate(lines):
    m = re.match(r"^(\d+)\. ", l)
    if m and int(m.group(1)) > 1:
        j = i - 1
        while j >= 0 and not lines[j].strip():
            j -= 1
        if j >= 0 and not re.match(r"^\d+\. |^\s", lines[j]):
            lines[i] = f"{m.group(1)}. ENUMSTARTPH{m.group(1)}X " + l[m.end():]
body = "\n".join(lines)

body = code_spans(body)
body = escape_prose(body)
captions = [int(n) for n in re.findall(r"(?m)^\*Table (\d+):", body)]
assert captions == list(range(1, len(captions) + 1)), f"Bad Table numbering: {captions}"
body, ntab = tables(body)
assert ntab == len(captions), (ntab, captions)

credit = (
    "## Typesetting acknowledgement\n\nThis manuscript was typeset using Rxiv-Maker, developed by Bruno M. Saraiva, "
    "Rita Carlota, António D. Brito, Iván Hidalgo-Cenalmor, Guillaume Jacquemet and Ricardo Henriques. Citation: "
    "“Rxiv-Maker: an automated template engine for streamlined scientific publications,” Journal of Cell Science "
    "(2026), doi:10.1242/jcs.265183. The supplied MIT-licensed distribution and its README citation are retained "
    "with the build sources.\n"
)

ref_items = [l.strip()[2:] for l in refs.strip().splitlines() if l.strip()]
assert ref_items and all(l.strip().startswith("- ") for l in refs.strip().splitlines() if l.strip())

prose = lambda s: escape_prose(code_spans(s))
main = (
    f"# {TITLE}\n\n## Abstract\n\n{prose(abstract.strip())}\n\n"
    f"{body.strip()}\n\n{credit}\n## References\n\n"
)
main += (
    "{{tex:\n\\begin{list}{}{\\setlength{\\leftmargin}{1.6em}\\setlength{\\itemindent}{-1.6em}"
    "\\setlength{\\itemsep}{2pt}\\setlength{\\parsep}{0pt}\\small}\n"
    + "\n".join("\\item " + cell_tex(escape_prose(code_spans(r))) for r in ref_items)
    + "\n\\end{list}\n}}\n"
)

LEVEL = {2: "section", 3: "subsection", 4: "subsubsection"}


def heading(m):
    num, text = re.match(r"((?:\d+(?:\.\d+)*\.?\s+)?)(.*)", m.group(2)).groups()
    return "{{tex:\\" + LEVEL[len(m.group(1))] + "*{" + num + cell_tex(text) + "}}}"


head_main, rest_main = main.split("\n## 1.", 1)
main = head_main + "\n## Main\n\n" + re.sub(r"(?m)^(#{2,4}) (.+)$", heading, "## 1." + rest_main)
main = restore_code(main, raw=False)
(MAN / "code_blocks.json").write_text(json.dumps(BLOCKS, indent=1) + "\n", encoding="utf-8")
assert "CODEPH" not in main
(MAN / "01_MAIN.md").write_text(main, encoding="utf-8")

config = {
    "title": [{"long": TITLE}, {"short": SHORT}, {"lead_author": "Nelson"}],
    "date": "2026-12-16",
    "status": "preprint",
    "use_line_numbers": False,
    "license": "CC BY 4.0",
    "acknowledge_rxiv_maker": False,
    "enable_doi_validation": False,
    "enable_inline_doi_resolution": False,
    "keywords": [
        "Nested cellular automata",
        "Cell-as-CA hypothesis",
        "Pure-integer protein folding",
        "FiberBrain",
        "Whole-cell proteostasis",
        "GroEL/GroES",
        "Lean 4 formal verification",
    ],
    "authors": [{"name": AUTHOR, "affiliations": ["Independent"], "corresponding_author": True, "email": EMAIL}],
    "affiliations": [{"shortname": "Independent", "full_name": "Independent researcher", "location": ""}],
    "bibliography": "03_REFERENCES.bib",
    "citation_style": "numbered",
}
(MAN / "00_CONFIG.yml").write_text(yaml.safe_dump(config, sort_keys=False, allow_unicode=True), encoding="utf-8")
(MAN / "03_REFERENCES.bib").write_text(
    "@article{saraiva2026rxiv, author={Saraiva, Bruno M. and Carlota, Rita and Brito, Ant{\\'o}nio D. and "
    "Hidalgo-Cenalmor, Iv{\\'a}n and Jacquemet, Guillaume and Henriques, Ricardo}, title={Rxiv-Maker: an automated "
    "template engine for streamlined scientific publications}, journal={Journal of Cell Science}, year={2026}, "
    "doi={10.1242/jcs.265183}}\n",
    encoding="utf-8",
)

t = (ROOT / "rxiv-maker-main/src/tex/template.tex").read_text(encoding="utf-8")
t = t.replace(
    "\\documentclass[times, twoside]{rxiv_maker_style}",
    "\\documentclass[times, twoside, onecolumn, rmabstract]{rxiv_maker_style}",
)
unicode_decls = "\n".join([
    "\\usepackage[utf8]{inputenc}",
    "\\usepackage{booktabs,longtable,array,xurl}",
    "\\usepackage[scaled=0.88]{zi4}",
    "\\DisableLigatures[-]{encoding=*,family=tt*}",
    "\\DeclareUnicodeCharacter{00AC}{\\ensuremath{\\neg}}",
    "\\DeclareUnicodeCharacter{00B1}{\\ensuremath{\\pm}}",
    "\\DeclareUnicodeCharacter{00B2}{\\ensuremath{^2}}",
    "\\DeclareUnicodeCharacter{00B3}{\\ensuremath{^3}}",
    "\\DeclareUnicodeCharacter{00C5}{\\AA}",
    "\\DeclareUnicodeCharacter{00D7}{\\ensuremath{\\times}}",
    "\\DeclareUnicodeCharacter{0394}{\\ensuremath{\\Delta}}",
    "\\DeclareUnicodeCharacter{039B}{\\ensuremath{\\Lambda}}",
    "\\DeclareUnicodeCharacter{03A0}{\\ensuremath{\\Pi}}",
    "\\DeclareUnicodeCharacter{03A3}{\\ensuremath{\\Sigma}}",
    "\\DeclareUnicodeCharacter{03A6}{\\ensuremath{\\Phi}}",
    "\\DeclareUnicodeCharacter{03A8}{\\ensuremath{\\Psi}}",
    "\\DeclareUnicodeCharacter{03B1}{\\ensuremath{\\alpha}}",
    "\\DeclareUnicodeCharacter{03B2}{\\ensuremath{\\beta}}",
    "\\DeclareUnicodeCharacter{03B3}{\\ensuremath{\\gamma}}",
    "\\DeclareUnicodeCharacter{03BC}{\\textmu}",
    "\\DeclareUnicodeCharacter{03C4}{\\ensuremath{\\tau}}",
    "\\DeclareUnicodeCharacter{03C9}{\\ensuremath{\\omega}}",
    "\\DeclareUnicodeCharacter{2013}{--}",
    "\\DeclareUnicodeCharacter{2014}{---}",
    "\\DeclareUnicodeCharacter{2102}{\\ensuremath{\\mathbb{C}}}",
    "\\DeclareUnicodeCharacter{211D}{\\ensuremath{\\mathbb{R}}}",
    "\\DeclareUnicodeCharacter{2192}{\\ensuremath{\\to}}",
    "\\DeclareUnicodeCharacter{2194}{\\ensuremath{\\leftrightarrow}}",
    "\\DeclareUnicodeCharacter{2200}{\\ensuremath{\\forall}}",
    "\\DeclareUnicodeCharacter{2208}{\\ensuremath{\\in}}",
    "\\DeclareUnicodeCharacter{221A}{\\ensuremath{\\sqrt{}}}",
    "\\DeclareUnicodeCharacter{2227}{\\ensuremath{\\land}}",
    "\\DeclareUnicodeCharacter{2228}{\\ensuremath{\\lor}}",
    "\\DeclareUnicodeCharacter{2243}{\\ensuremath{\\simeq}}",
    "\\DeclareUnicodeCharacter{2248}{\\ensuremath{\\approx}}",
    "\\DeclareUnicodeCharacter{2260}{\\ensuremath{\\neq}}",
    "\\DeclareUnicodeCharacter{2264}{\\ensuremath{\\le}}",
    "\\DeclareUnicodeCharacter{2265}{\\ensuremath{\\ge}}",
    "\\DeclareUnicodeCharacter{22C5}{\\ensuremath{\\cdot}}",
    "\\DeclareUnicodeCharacter{2082}{\\textsubscript{2}}",
    "\\newsavebox{\\fitmathbox}\\newcommand{\\fitmath}[1]{\\sbox{\\fitmathbox}{$\\displaystyle #1$}"
    "\\ifdim\\wd\\fitmathbox>\\linewidth\\resizebox{\\linewidth}{!}{\\usebox{\\fitmathbox}}\\else\\usebox{\\fitmathbox}\\fi}",
    "\\hypersetup{pdftitle={" + TITLE + "},pdfauthor={" + AUTHOR + "},"
    "pdfkeywords={" + ", ".join(config["keywords"]) + "}}",
])
t = t.replace("\\usepackage{blindtext} % For demo content only", unicode_decls)
t = t.replace("\\begin{document}", "\\begin{document}\n\\onecolumn", 1)
t = t.replace(
    "\\begin{document}",
    "\\makeatletter\\renewenvironment{abstract}{\\section*{Abstract}\\normalsize"
    "\\setlength{\\parskip}{0.5em}\\setlength{\\parindent}{0pt}}{\\par\\medskip}\\makeatother\n\\begin{document}",
    1,
)
t = t.replace(
    "\\begin{document}",
    "\\makeatletter\\titlespacing*{\\subsection}{0pc}{1.2ex \\@plus2pt \\@minus1pt}{0.5em}"
    "\\titlespacing*{\\subsubsection}{0pc}{1.0ex \\@plus2pt \\@minus1pt}{0.5em}\\makeatother\n\\begin{document}",
    1,
)
t = t.replace(
    "<PY-RPL:MANUSCRIPT-PREPARATION-BLOCK>",
    "\\begin{manuscriptinfo}\n"
    "The manuscript text and figures are licensed under Creative Commons Attribution 4.0 International (CC BY 4.0); "
    "the Godot 4.7.2 simulation sources (FiberFold), companion tissue-scale CA models, "
    "and five-kernel Lean 4 formal verification suite (125 library theorems plus 19 Comparator theorems across 5 modules) "
    "are released under the MIT License and archived for independent inspection alongside this preprint.\n"
    "\\end{manuscriptinfo}",
)
t = t.replace("\\begin{exauthor}\n<PY-RPL:EXTENDED-AUTHOR-INFO>\n\\end{exauthor}", "")
t = t.replace("\\section*{Bibliography}\n<PY-RPL:BIBLIOGRAPHY>", "")
t = t[:t.index("\\onecolumn\n\\newpage")] + "\\end{document}\n"
(ROOT / "scripts/preprint-template.tex").write_text(t, encoding="utf-8")
print(f"01_MAIN.md: {len(main):,} chars; {nimg} figures, {ntab} tables; template written")
