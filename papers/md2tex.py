#!/usr/bin/env python3
"""Convert the Markdown dialect shared by the paper packages to LaTeX."""
import re
import shutil
from pathlib import Path

PAPERS_URL = "https://github.com/y4le/math-reversible-perron-completion-bounds/blob/main/papers"

PREAMBLE = r"""\documentclass[11pt]{article}
\usepackage[T1]{fontenc}
\usepackage[utf8]{inputenc}
\usepackage{lmodern}
\usepackage[margin=1in]{geometry}
\usepackage{microtype}
\usepackage{amsmath,amsthm,amssymb}
\usepackage{array}
\usepackage{booktabs}
\usepackage{tikz}
\usepackage[hidelinks]{hyperref}

\theoremstyle{plain}
\newtheorem*{namedthm*}{\thmlabel}
\newcommand{\thmlabel}{}
\newenvironment{numbered}[1]{\renewcommand{\thmlabel}{#1}\begin{namedthm*}}{\end{namedthm*}}
\theoremstyle{remark}
\newtheorem*{namedrem*}{\remlabel}
\newcommand{\remlabel}{}
\newenvironment{numberedremark}[1]{\renewcommand{\remlabel}{#1}\begin{namedrem*}}{\end{namedrem*}}
\newcommand{\code}[1]{\texttt{#1}}
\setlength{\belowcaptionskip}{4pt}

"""

STANDALONE = r"""\documentclass[11pt]{article}
\usepackage[T1]{fontenc}
\usepackage{lmodern}
\usepackage{amsmath}
\usepackage{tikz}
\begin{document}
\newsavebox\figbox
\sbox\figbox{%s}
\hoffset=-1in \voffset=-1in
\setbox0\hbox{\kern6pt\vbox{\kern6pt\hbox{\usebox\figbox}\kern6pt}\kern6pt}
\pdfpagewidth=\wd0 \pdfpageheight=\dimexpr\ht0+\dp0\relax
\shipout\box0
\end{document}
"""

AUTHOR = re.compile(r"^[A-Z][a-z]+( [A-Z][a-z.]*)+$")
IMAGE = re.compile(r"^!\[([^\]]*)\]\(([^)]+)\)$")
THM = re.compile(r"^\*\*(Theorem|Proposition|Lemma|Corollary|Remark) (\d+)\.\*\*\s*")
RUNIN = re.compile(r"^\*([^*]+?)\*\s+")
LIST = re.compile(r"^(- |\d+\. )")


def escape_text(t):
    t = t.replace("\\", "\\textbackslash{}")
    for a, b in [("&", "\\&"), ("%", "\\%"), ("#", "\\#"), ("_", "\\_"), ("~", "\\~{}")]:
        t = t.replace(a, b)
    t = t.replace("LaTeX", "\\LaTeX{}")
    t = t.replace("⇔", "$\\Leftrightarrow$").replace("⇒", "$\\Rightarrow$")
    t = t.replace("−", "$-$").replace("ℝᵈ", "$\\mathbb{R}^d$")
    t = re.sub(r'"([^"]+)"', r"``\1''", t)
    return t


def code(c):
    c = c.replace("_", "\\_\\allowbreak{}").replace("/", "/\\allowbreak{}")
    return "\\code{" + c + "}"


def inline(t):
    """Convert one paragraph of inline Markdown, leaving math untouched."""
    out = []
    pos = 0
    pat = re.compile(r"\$\$(.+?)\$\$|\$(.+?)\$|`([^`]+)`"
                     r"|<(https?://[^>]+)>|\[([^\]]+)\]\(([^)]+)\)",
                     re.S)
    for m in pat.finditer(t):
        out.append(("text", t[pos:m.start()]))
        if m.group(1) is not None:
            out.append(("raw", "\\[" + m.group(1) + "\\]"))
        elif m.group(2) is not None:
            out.append(("raw", "$" + m.group(2) + "$"))
        elif m.group(3) is not None:
            out.append(("raw", code(m.group(3))))
        elif m.group(4) is not None:
            out.append(("raw", "\\url{" + m.group(4) + "}"))
        else:
            out.append(("raw", "\\href{" + m.group(6) + "}{" + escape_text(m.group(5)) + "}"))
        pos = m.end()
    out.append(("text", t[pos:]))
    # Emphasis may span math, so mark it on the whole paragraph with raw parts held out.
    raws = []
    res = []
    for kind, s in out:
        if kind == "raw":
            res.append("\x00%d\x00" % len(raws))
            raws.append(s)
        else:
            res.append(escape_text(s))
    s = "".join(res)
    s = re.sub(r"\*\*(.+?)\*\*", r"\\textbf{\1}", s)
    s = re.sub(r"(?<![\w*])\*(?!\s)(.+?)(?<!\s)\*(?![\w*])", r"\\emph{\1}", s)
    return re.sub(r"\x00(\d+)\x00", lambda m: raws[int(m.group(1))], s)


def blocks(md):
    cur = []
    for line in md.split("\n"):
        if line.strip() == "":
            if cur:
                yield cur
                cur = []
        else:
            cur.append(line)
    if cur:
        yield cur


def list_items(lines):
    items = []
    for ln in lines:
        if LIST.match(ln):
            items.append(LIST.sub("", ln, count=1))
        else:
            items[-1] += " " + ln.strip()
    return items


def render_list(lines):
    env = "enumerate" if re.match(r"^\d+\. ", lines[0]) else "itemize"
    body = "\n".join("  \\item " + inline(it) for it in list_items(lines))
    return "\\begin{%s}\n%s\n\\end{%s}" % (env, body, env)


def render_quote(lines):
    """Typeset a Markdown blockquote as a framed light-gray box the width of the text."""
    body = [re.sub(r"^>\s?", "", ln) for ln in lines]
    if re.match(r"^\[![A-Z]+\]$", body[0].strip()):
        body = body[1:]  # A GitHub alert marker such as [!IMPORTANT].
    paras, cur = [], []
    for ln in body + [""]:
        if ln.strip():
            cur.append(ln.strip())
        elif cur:
            paras.append(inline(" ".join(cur)))
            cur = []
    return ("\\par\\medskip\\begingroup\n"
            "\\setlength{\\fboxsep}{7pt}\\setlength{\\fboxrule}{0.5pt}%\n"
            "\\noindent\\fcolorbox{black!35}{black!4}{\\begin{minipage}"
            "{\\dimexpr\\linewidth-2\\fboxsep-2\\fboxrule\\relax}\n"
            "\\small\\setlength{\\parskip}{4pt}\n" + "\n\n".join(paras)
            + "\n\\end{minipage}}\\endgroup\\par\\medskip")


def render_table(lines, caption):
    rows = [[c.strip() for c in ln.strip().strip("|").split("|")] for ln in lines]
    header, align, body = rows[0], rows[1], rows[2:]
    wide = len(header) == 3
    if wide:
        spec = (">{\\raggedright\\arraybackslash}p{3.3cm}>{\\raggedright\\arraybackslash}p{4.2cm}"
                ">{\\raggedright\\arraybackslash}p{7.4cm}")
    else:
        spec = "".join("r" if a.endswith(":") else "l" for a in align)
    out = ["\\begin{table}[htbp]", "\\centering", "\\small" if wide else "",
           "\\caption{" + inline(caption) + "}", "\\begin{tabular}{" + spec + "}", "\\toprule",
           " & ".join(inline(h) for h in header) + " \\\\", "\\midrule"]
    out += [" & ".join(inline(c) for c in r) + " \\\\" for r in body]
    out += ["\\bottomrule", "\\end{tabular}", "\\end{table}"]
    return "\n".join(x for x in out if x)


def main(src, dst, *, preamble=PREAMBLE, figure="", explainer_figures=None):
    md = src.read_text()
    if explainer_figures is not None:
        # Link the companion title directly to the paper PDF, preserving its italics.
        companion = r"\]\(([^)/]+)\.md\)(\*?)\s+\(\[PDF\]\(\1\.pdf\)\)"
        md, count = re.subn(companion, r"](" + PAPERS_URL + r"/\1.pdf)\2", md)
        if count != 1:
            raise ValueError(f"{src.name}: expected one companion paper link")
    bl = list(blocks(md))
    pre = preamble
    if explainer_figures is not None:
        pre = pre.replace("\\usepackage[hidelinks]", "\\usepackage{float}\n\\usepackage[hidelinks]")
        pre += "\\setcounter{secnumdepth}{0}\n"
    out = [pre]
    i = 0
    in_abstract = False
    in_proof = False
    back_matter = False
    caption = None
    while i < len(bl):
        b = bl[i]
        first = b[0]
        text = " ".join(x.strip() for x in b)
        if first.startswith("# "):
            author = ""
            if i + 1 < len(bl) and len(bl[i + 1]) == 1 and AUTHOR.match(bl[i + 1][0]):
                author = bl[i + 1][0]
                i += 1
            meta = "\\hypersetup{pdftitle={%s}, pdfauthor={%s}}\n" % (first[2:], author)
            out.append(meta + "\\title{" + inline(first[2:]) + "}\n\\author{" + author + "}\n"
                       "\\date{}\n\\begin{document}\n\\maketitle")
        elif first.startswith("## "):
            if in_abstract:
                out.append("\\end{abstract}")
                in_abstract = False
            head = first[3:]
            if head == "Abstract":
                out.append("\\begin{abstract}")
                in_abstract = True
            elif head == "Acknowledgments and AI assistance":
                # Starts the back-matter page, so References below it needs no page break.
                out.append("\\clearpage\n\\section*{" + head + "}\n\\small")
                back_matter = True
            elif head == "References":
                brk = "" if back_matter else "\\clearpage\n"
                tight = ("\n\\makeatletter\\def\\@listi{\\leftmargin\\leftmargini\\topsep 2pt"
                         "\\parsep 0pt\\itemsep 1pt}\\let\\@listI\\@listi\\makeatother")
                out.append(brk + "\\section*{References}\n\\small\\raggedright" + tight)
            elif head.startswith("Appendix A. "):
                # Start the appendix on a new page.
                title = inline(head[len("Appendix A. "):])
                out.append("\\clearpage\n\\appendix\n\\section{" + title + "}")
            else:
                title = re.sub(r"^\d+\.\s*", "", head)
                tex = inline(title)
                if "$" in title:
                    tex = "\\texorpdfstring{" + tex + "}{" + title.replace("$", "") + "}"
                out.append("\\section{" + tex + "}")
        elif first.startswith(">"):
            out.append(render_quote(b))
        elif first.startswith("Table ") and re.match(r"^Table \d+\. ", first):
            caption = re.sub(r"^Table \d+\.\s*", "", text)
        elif first.startswith("|"):
            out.append(render_table(b, caption or ""))
            caption = None
        elif first.startswith("$$"):
            out.append("\\[" + text.strip("$").strip() + "\\]")
        elif explainer_figures is not None and IMAGE.match(text):
            alt, path = IMAGE.match(text).groups()
            out.append("\\begin{figure}[H]\n\\centering" + explainer_figures[path]
                       + "\\caption{" + inline(alt) + "}\n\\end{figure}")
        elif LIST.match(first):
            out.append(render_list(b))
        elif THM.match(text):
            kind, num = THM.match(text).groups()
            body = inline(THM.sub("", text))
            env = "numberedremark" if kind == "Remark" else "numbered"
            parts = ["\\begin{%s}{%s %s}" % (env, kind, num), body]
            if i + 1 < len(bl) and LIST.match(bl[i + 1][0]):
                parts.append(render_list(bl[i + 1]))
                i += 1
            parts.append("\\end{%s}" % env)
            out.append("\n".join(parts))
        else:
            para = text
            opened = ""
            m = re.match(r"^\*(Proof(?: sketch)?)\.\*\s*", para)
            if m:
                label = m.group(1)
                opened = "\\begin{proof}" + ("[Proof sketch]" if label != "Proof" else "")
                para = para[m.end():]
                in_proof = True
            closing = ""
            if in_proof and "$\\square$" in para:
                para = para.replace("$\\square$", "").rstrip()
                closing = "\\end{proof}"
                in_proof = False
            rm = RUNIN.match(para)
            if rm and not para.startswith("**"):
                para = "\\emph{" + inline(rm.group(1)) + "} " + inline(para[rm.end():])
            else:
                para = inline(para)
            fig = "Figure 1 of the PDF draws" in text
            para = para.replace("Figure 1 of the PDF draws", "Figure~\\ref{fig:phase} draws")
            out.append("\n".join(x for x in [opened, para, closing] if x))
            if fig:
                out.append(figure)
        i += 1
    if in_abstract:
        out.append("\\end{abstract}")
    out.append("\\end{document}")
    dst.write_text("\n\n".join(out) + "\n")


def pdflatex():
    return shutil.which("pdflatex") or str(Path.home() / ".local/bin/pdflatex")
