#!/usr/bin/env python3
"""Build the Perron-completion paper, or its explainer and SVGs with --explainer."""

import argparse
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

PAPER_DIR = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(PAPER_DIR))
import md2tex  # noqa: E402
from check import RING_LABELS, RING_RATES  # noqa: E402

STEM = "reversible-perron-completion-bounds"
WARN = re.compile(r"Overfull|Underfull|undefined|Warning|^! ")

EXTREMIZERS = r"""
\begin{tikzpicture}[font=\small,
  vertex/.style={circle,draw,thick,minimum size=8mm,inner sep=0pt},
  markedstate/.style={vertex,fill=black!14},
  flowtext/.style={font=\footnotesize,inner sep=1pt,fill=white}]
  \begin{scope}
    \fill[black!6,rounded corners] (-.58,-.58) rectangle (3.08,.58);
    \node[font=\footnotesize,above] at (1.25,.61) {measured block};
    \node[markedstate] (p) at (0,0) {$P_1$};
    \node[markedstate] (q) at (2.5,0) {$P_2$};
    \node[vertex] (r) at (1.25,-1.85) {$C$};
    \draw[thick] (p) -- node[flowtext] {$F_{12}$} (q);
    \draw[thick] (p) -- node[flowtext,pos=.54] {$u_1$} (r);
    \draw[thick] (q) -- node[flowtext,pos=.54] {$u_2$} (r);
    \draw[thick] (r) to[out=236,in=304,looseness=5]
      node[flowtext,below=1pt] {$e$} (r);
    \node[font=\footnotesize] at (1.25,-3.35) {quotient $Q$};
  \end{scope}
  \begin{scope}[xshift=6.7cm]
    \fill[black!6,rounded corners] (-.58,-.58) rectangle (3.08,.58);
    \node[font=\footnotesize,above] at (1.25,.61) {measured block};
    \node[markedstate] (p) at (0,0) {$P_1$};
    \node[markedstate] (q) at (2.5,0) {$P_2$};
    \node[vertex] (a) at (0,-1.85) {};
    \node[vertex] (b) at (2.5,-1.85) {};
    \node[vertex,font=\footnotesize] (h) at (4.0,-1.85) {hold};
    \draw[thick] (p) -- node[flowtext] {$F_{12}$} (q);
    \draw[thick] (p) -- node[flowtext] {$u_1$} (a);
    \draw[thick] (q) -- node[flowtext] {$u_2$} (b);
    \draw[thick] (h) to[out=236,in=304,looseness=5]
      node[flowtext,below=1pt] {$e$} (h);
    \node[font=\footnotesize] at (1.7,-3.35) {upper construction $H$};
  \end{scope}
\end{tikzpicture}
"""

INTERVAL = r"""
\begin{tikzpicture}[font=\footnotesize,x=1cm,y=1cm]
  \node[anchor=east,align=right] at (1.55,1.14) {all reversible};
  \node[anchor=east,align=right] at (1.55,0) {connected only};
  \draw[gray!55,dashed] (%(middle)s,0) -- (%(middle)s,1.14);
  \foreach \y in {0,1.14} {
    \draw[line width=3pt,gray!42] (%(low)s,\y) -- (%(high)s,\y);
    \fill (%(low)s,\y) circle (2.5pt);
    \fill (%(middle)s,\y) circle (2.5pt);
  }
  \fill (%(high)s,1.14) circle (2.5pt);
  \draw[fill=white,thick] (%(high)s,0) circle (2.5pt);
  \node[above=4pt,align=center] at (%(low)s,1.14) {$%(low_label)s$\\opposite marks};
  \node[below=4pt,align=center] at (%(middle)s,0) {$%(middle_label)s$\\two steps apart};
  \node[above=4pt,align=center] at (%(high)s,1.14) {$%(high_label)s$\\upper endpoint};
\end{tikzpicture}
"""


def interval_figure():
    values = {}
    for key, value, label in zip(("low", "middle", "high"), RING_RATES, RING_LABELS):
        values[key] = f"{2.12 + 35 * (float(value) - 1.39):.5f}"
        values[key + "_label"] = label
    return INTERVAL % values


def paper_figure(tikz, caption, label):
    return (
        "\\begin{figure}[!htbp]\n\\centering\n" + tikz.strip()
        + "\n\\caption{" + caption + "}\n\\label{" + label + "}\n\\end{figure}"
    )


def compile_pdf(tex, passes):
    """Require a clean settled LaTeX log and discard the auxiliary files."""
    env = dict(os.environ, SOURCE_DATE_EPOCH="0", FORCE_SOURCE_DATE="1")
    log = tex.with_suffix(".log")
    try:
        for _ in range(passes):
            subprocess.run(
                [md2tex.pdflatex(), "-interaction=nonstopmode", "-halt-on-error", tex.name],
                cwd=tex.parent, check=True, env=env, stdout=subprocess.DEVNULL,
            )
        warnings = [line for line in log.read_text(errors="replace").splitlines()
                    if WARN.search(line)]
        if warnings:
            raise SystemExit("LaTeX reported:\n" + "\n".join(warnings))
    except subprocess.CalledProcessError:
        if log.exists():
            print(log.read_text(errors="replace"), file=sys.stderr)
        raise
    finally:
        for suffix in (".aux", ".log", ".out"):
            tex.with_suffix(suffix).unlink(missing_ok=True)


def build_svgs(figures):
    with tempfile.TemporaryDirectory() as directory:
        tex = Path(directory, "figure.tex")
        for name, tikz in figures.items():
            tex.write_text(md2tex.STANDALONE % tikz)
            compile_pdf(tex, passes=1)
            svg = tex.with_suffix(".svg")
            subprocess.run(["pdftocairo", "-svg", tex.with_suffix(".pdf"), svg], check=True)
            source = svg.read_text()
            end = source.index(">", source.index("<svg")) + 1
            white = '\n<rect width="100%" height="100%" fill="#ffffff"/>'
            (PAPER_DIR / name).write_text(source[:end] + white + source[end:])


def build_explainer(src, tex, figures, preamble):
    md2tex.main(src, tex, preamble=preamble, explainer_figures=figures)
    source = tex.read_text()
    for heading in (
        "The endpoints and every value between them", "Two markings of the same ring"
    ):
        marker = rf"\section{{{heading}}}"
        assert source.count(marker) == 1
        source = source.replace(marker, "\\newpage\n" + marker)
    tex.write_text(source)
    build_svgs(figures)


def build_paper(src, tex, interval, preamble):
    preamble = preamble.replace("[margin=1in]", "[margin=0.88in]", 1)
    figure = paper_figure(
        EXTREMIZERS,
        r"""Two marked states in the endpoint constructions. Both retain $F$ and the marked
masses. In $Q$, the hidden flow $e$ is a loop at $C$. In $H$, the private neighbors have
mass $u_i$ and the holding state has mass $e$. Marked self-loops are part of $F$ and are
omitted from the drawing.""",
        "fig:phase",
    )
    md2tex.main(src, tex, preamble=preamble, figure=figure)
    source = tex.read_text()
    assert source.count("Figure 2 locates") == 1
    source = source.replace("Figure 2 locates", r"Figure~\ref{fig:ring} locates")
    marker = "irreducible completions approach it from below by Theorem 4."
    assert source.count(marker) == 1
    source = source.replace(marker, marker + "\n\n" + paper_figure(
        interval,
        r"""The six-cycle block at weights $(2,2)$. The two placements give the same
stationary masses and measured flows. The interval for irreducible completions excludes
the right endpoint because $e=1/2$.""",
        "fig:ring",
    ))
    marker = r"\section{Formal verification and code availability}"
    assert source.count(marker) == 1
    source = source.replace(marker, "\\small\n" + marker.replace(r"\section", r"\section*"))
    tex.write_text(source)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--explainer", action="store_true", help="build explainer and figures")
    args = parser.parse_args()
    stem = STEM + ("-explainer" if args.explainer else "")
    src = PAPER_DIR / (stem + ".md")
    tex = src.with_suffix(".tex")
    assert md2tex.PREAMBLE.count("[11pt") == 1
    preamble = md2tex.PREAMBLE.replace("[11pt", "[12pt", 1)
    interval = interval_figure()
    figures = {
        "figures/perron-completion-extremizers.svg": EXTREMIZERS,
        "figures/perron-completion-interval.svg": interval,
    }
    if args.explainer:
        build_explainer(src, tex, figures, preamble)
    else:
        build_paper(src, tex, interval, preamble)
    compile_pdf(tex, passes=2)


if __name__ == "__main__":
    main()
