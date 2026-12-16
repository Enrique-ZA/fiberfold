"""Rxiv-Maker Markdown -> TeX -> PDF for FiberFold Draft.md (three pdflatex passes)."""
from pathlib import Path
import importlib
import json
import re
import shutil
import subprocess
import yaml

ROOT = Path(__file__).resolve().parents[1]
MAN, OUT = ROOT / "MANUSCRIPT", ROOT / "PDF"
OUT.mkdir(exist_ok=True)
gp = importlib.import_module("rxiv_maker.engines.operations.generate_preprint")
gp.get_template_path = lambda: ROOT / "scripts/preprint-template.tex"
config = yaml.safe_load((MAN / "00_CONFIG.yml").read_text(encoding="utf-8"))
for p in (ROOT / "rxiv-maker-main/src/tex/style").iterdir():
    shutil.copy2(p, OUT / p.name)
shutil.copy2(MAN / "03_REFERENCES.bib", OUT / "03_REFERENCES.bib")
shutil.copytree(MAN / "FIGURES", OUT / "FIGURES", dirs_exist_ok=True)
tex = Path(gp.generate_preprint(str(OUT), config, str(MAN)))
tex = tex if tex.is_absolute() else OUT / tex
s = tex.read_text(encoding="utf-8")

assert s.count("\\section*{Main}\n") == 1
s = s.replace("\\section*{Main}\n", "")

for key, code in json.loads((MAN / "code_blocks.json").read_text(encoding="utf-8")).items():
    assert s.count(key) == 1, key
    s = s.replace(key, "\n\\begin{quote}\\footnotesize\n\\begin{verbatim}\n" + code + "\n\\end{verbatim}\n\\end{quote}\n")

s = s.replace("QUOTEBEGINPH", "\n\\begin{quote}\\setlength{\\parskip}{0.45em}\n")
s = s.replace("QUOTEENDPH", "\n\\end{quote}\n")
assert "QUOTEBEGINPH" not in s and "QUOTEENDPH" not in s

s, _ = re.subn(
    r"\\begin\{enumerate\}(\s*)\\item ENUMSTARTPH(\d+)X ?",
    lambda m: "\\begin{enumerate}\\setcounter{enumi}{" + str(int(m.group(2)) - 1) + "}" + m.group(1) + "\\item ",
    s,
)
assert "ENUMSTARTPH" not in s, "list marker left in the TeX"

s, ndisp = re.subn(r"\$\$(.+?)\$\$", lambda m: "\\[\\fitmath{" + m.group(1).strip() + "}\\]", s, flags=re.S)
tex.write_text(s, encoding="utf-8")

for i in range(3):
    r = subprocess.run(
        ["pdflatex", "-interaction=nonstopmode", "-halt-on-error", tex.name],
        cwd=OUT,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        errors="replace",
    )
    (OUT / f"pass-{i + 1}.log").write_text(r.stdout, encoding="utf-8")
    if r.returncode:
        print(r.stdout[-4000:])
        raise SystemExit(r.returncode)

shutil.copy2(tex.with_suffix(".pdf"), ROOT / "Draft.pdf")
print("Finished:", ROOT / "Draft.pdf", f"(display eqs fitted: {ndisp})")
