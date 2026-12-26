# SPDX-License-Identifier: MIT
"""Rebuild thresholds.svg with Python 3.12 and its standard library.

The horizontal coordinate is g.  The vertical coordinate is u = g + g^3 P.
For 0 < g < 1/sqrt(2), put t = 1 - g/u and q = g^2. Multiplying the
logarithmic margin (9) by 1/B yields

    f(t) = (t+q) log(1+t/q) + 2 log(1-t) + t.

The positive crossing is unique. Indeed, f(0) = f'(0) = 0 and f''(t) =
1/(q+t) - 2/(1-t)^2 decreases strictly from a positive value. Moreover
f(t) tends to minus infinity as t approaches 1. Endpoints are limits only.
Curves are numerical illustrations. The two marked witnesses are proved
separately in the Lean source TIN/Opening.lean.
"""
from decimal import Decimal as D, getcontext
from pathlib import Path
from xml.etree import ElementTree
from xml.sax.saxutils import escape

getcontext().prec = 40
TOP = D("0.5").exp()
END = D("0.5").sqrt()
TOL = D("1e-12")
N = 160


def margin(g, u):
    q = g * g
    t = 1 - g / u
    return (t + q) * (1 + t/q).ln() + 2 * (1 - t).ln() + t


def sample(g):
    old = ((g*g + 4).sqrt() - g) / 2
    if g == 0:
        return (D(0), D(1), TOP)
    if g == END:
        return (END, END, END)
    lo, hi = old, TOP
    assert END < old < 1 and abs(old**2 + g*old - 1) < D("1e-35")
    assert margin(g, lo) > 0 > margin(g, hi)
    while hi - lo > TOL:
        mid = (lo + hi) / 2
        if margin(g, mid) >= 0:
            lo = mid
        else:
            hi = mid
    assert old < lo < hi < TOP
    assert margin(g, lo) >= 0 > margin(g, hi)
    return (g, old, (lo + hi)/2)


def main():
    gains = {END * (D(i)/N)**2 for i in range(N+1)}
    gains.update((D(1)/5, D(2)/3))
    rows = [sample(g) for g in sorted(gains)]
    assert len(rows) == N + 3
    assert all(a[2] > b[2] for a, b in zip(rows, rows[1:]))
    assert margin(D(1)/5, D(1)) > 0 > margin(D(2)/3, D(1))
    print(len(rows) - 2, "interior gains, bracket width <=", TOL)
    print("g, u_old, u_log at 1/5:", *next(r for r in rows if r[0] == D(1)/5))
    navy, teal, copper = "#15374a", "#09655d", "#a54d29"
    muted, bg = "#506877", "#fbfaf6"
    x = lambda g: 82 + 772 * float(g) / float(END)
    y = lambda u: 65 + 300 * (float(TOP) - float(u)) / float(TOP - END)
    path = lambda k: " ".join(f"{x(r[0]):.3f},{y(r[k]):.3f}" for r in rows)
    new, old = path(2), path(1)
    lines = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="900" height="474" viewBox="0 0 900 474" role="img" aria-labelledby="title desc">',
        '<title id="title">Symmetric channels at a specified cross-gain magnitude</title>',
        '<desc id="desc">The logarithmic test extends the earlier sufficient condition. Its reduced threshold approaches the square root of e as the gain tends to zero. At u equal to one, TIN achieves sum capacity for power 100 and gain 1/5. At power 9/8 and gain 2/3, time division beats TIN.</desc>',
        f'<rect width="900" height="474" fill="{bg}"/>',
        '<g font-family="Arial, Helvetica, sans-serif" font-size="17">',
    ]
    add = lines.append

    def text(px, py, value, color=navy, size=17, anchor="start", bold=False):
        weight = 700 if bold else 400
        add(f'<text x="{px:.2f}" y="{py:.2f}" text-anchor="{anchor}" fill="{color}" font-size="{size}" font-weight="{weight}">{escape(value)}</text>')

    def line(x1, y1, x2, y2, color, width=1, dash=""):
        style = f' stroke-dasharray="{dash}"' if dash else ""
        add(f'<path d="M{x1:.2f} {y1:.2f} L{x2:.2f} {y2:.2f}" stroke="{color}" stroke-width="{width}"{style}/>')

    def point(px, py, radius, fill, stroke):
        add(f'<circle cx="{px:.2f}" cy="{py:.2f}" r="{radius}" fill="{fill}" stroke="{stroke}" stroke-width="2.5"/>')

    text(82, 30, "Reduced parameter   u = g(1 + g²P)", size=19, bold=True)
    text(854, 457, "Cross-gain magnitude   g", anchor="end", size=18, bold=True)
    add(f'<polygon points="{new} {" ".join(reversed(old.split()))}" fill="#d4eae3"/>')
    for u in (0.8, 1.0, 1.2, 1.4):
        line(82, y(u), 854, y(u), "#a0b0b4" if u == 1 else "#d7dfdd", 1.25, "4 5" if u == 1 else "")
        text(68, y(u)+6, f"{u:.1f}", navy if u == 1 else muted, 17, "end", u == 1)
    for i in range(1, 7):
        line(x(i/10), 65, x(i/10), 406, "#d7dfdd")
    for g, label in [(0,"0")] + [(i/10, f"{i/10:.1f}") for i in range(1,7)] + [(END, "1/√2")]:
        line(x(g), 406, x(g), 412, navy)
        text(x(g), 432, label, muted, 17, "middle")
    line(82, 65, 854, 65, copper, 1.7, "8 6")
    text(68, 71, "√e", copper, 19, "end", True)
    text(854, 52, "Existence bound", copper, 17, "end")
    line(82, 365, 854, 365, muted, 1.7, "8 6")
    text(68, 371, "1/√2", navy, 17, "end", True)
    text(97, 389, "Quarter-disk intercept", muted)
    line(82, 62, 82, 406, navy, 1.5)
    line(82, 406, 862, 406, navy, 1.5)
    line(854, 365, 854, 406, muted, 1.3, "3 4")
    for data, color, width in [(old,navy,2.4),(new,teal,4)]:
        add(f'<polyline points="{data}" stroke="{color}" stroke-width="{width}" stroke-linejoin="round" fill="none"/>')
    for px, py, c in [(82,65,teal),(82,y(1),navy),(854,365,teal)]:
        point(px, py, 4.5, bg, c)
    text(268, 128, "Logarithmic test", teal, 19, bold=True)
    line(264, 134, 222, 181, teal, 1.5)
    text(113, 316, "Earlier test", navy, 17, bold=True)
    line(216, 302, 236, 294, navy, 1.4)
    xp, xn, yy = x(1/5), x(2/3), y(1)
    line(xp, yy, xp, 406, teal, 1.3, "4 4")
    line(xn, yy, xn, 406, copper, 1.3, "4 4")
    line(xp, yy, 365, 207, teal, 1.5)
    text(374, 203, "TIN is optimal", teal, 18, bold=True)
    text(374, 225, "g = 1/5,  P = 100", muted, 16)
    point(xp, yy, 7, teal, bg)
    line(xn, yy, 778, 207, copper, 1.5)
    text(768, 203, "TIN is suboptimal", copper, 18, "end", True)
    text(768, 225, "g = 2/3,  P = 9/8", muted, 16, "end")
    point(xn, yy, 8, bg, bg)
    line(xn-6, yy-6, xn+6, yy+6, copper, 3.4)
    line(xn-6, yy+6, xn+6, yy-6, copper, 3.4)
    add("</g></svg>")
    svg = "\n".join(lines) + "\n"
    ElementTree.fromstring(svg)
    Path(__file__).with_name("thresholds.svg").write_text(svg, encoding="utf-8")


if __name__ == "__main__":
    main()
