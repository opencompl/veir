#!/usr/bin/env python3
"""The figures of machine.md and proof.md: `python3 -I -B figures.py img [name...]` writes one SVG per
fig_* function (all of them, or the ones named). Edit this script, never the SVGs.

One colour, one concept, in every figure:
  blue = the code being run     orange = what moved in this step / frames
  purple = a handler            green = a claim about trees     grey = empty or not involved
"""
import os
import sys
from html import escape

P = {"ink": ("#111827", "#e6edf3"), "muted": ("#4b5563", "#9198a1"),
     "code": ("#1d4ed8", "#58a6ff"), "code-bg": ("#dbeafe", "#0c2d6b"),
     "tree": ("#15803d", "#3fb950"), "tree-bg": ("#dcfce7", "#04260f"),
     "key": ("#c2410c", "#f0883e"), "key-bg": ("#ffedd5", "#3d1d00"),
     "bad": ("#b91c1c", "#f85149"), "bad-bg": ("#fee2e2", "#3c0d10"),
     "hd": ("#7c3aed", "#a371f7"), "hd-bg": ("#ede9fe", "#2a1a4a"),
     "grey": ("#9ca3af", "#6e7681"), "grey-bg": ("#f3f4f6", "#21262d"),
     "paper": ("#ffffff", "#161b22")}
CSS = ("<style>" + "".join(f".f-{k}{{fill:{l}}}.s-{k}{{stroke:{l}}}" for k, (l, _) in P.items())
       + "@media (prefers-color-scheme: dark){"
       + "".join(f".f-{k}{{fill:{d}}}.s-{k}{{stroke:{d}}}" for k, (_, d) in P.items())
       + "}</style>")
FONT = "system-ui, -apple-system, 'Segoe UI', Helvetica, Arial, sans-serif"
ARROWS = ("ink", "key", "code", "tree", "bad", "grey", "hd")


class Fig:
    def __init__(s, w, h):
        s.w, s.h, s.p = w, h, []

    def box(s, x, y, w, h, c="paper", line="ink", sw=1.5, dash=False):
        d = ' stroke-dasharray="6 4"' if dash else ""
        s.p.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="5" '
                   f'class="f-{c} s-{line}" stroke-width="{sw}"{d}/>')

    def circle(s, x, y, r, c="paper", line="ink", sw=1.5):
        s.p.append(f'<circle cx="{x}" cy="{y}" r="{r}" class="f-{c} s-{line}" stroke-width="{sw}"/>')

    def text(s, x, y, t, size=14, c="ink", anchor="middle", bold=False):
        b = ' font-weight="bold"' if bold else ""
        s.p.append(f'<text x="{x}" y="{y}" font-family="{FONT}" font-size="{size}" '
                   f'text-anchor="{anchor}" class="f-{c}"{b}>{escape(t)}</text>')

    def lines(s, x, y, ts, size=14, c="ink", anchor="middle", gap=20, bold=False):
        for i, t in enumerate(ts):
            s.text(x, y + i * gap, t, size, c, anchor, bold)

    def arrow(s, x1, y1, x2, y2, c="ink", dash=False, sw=1.8):
        d = ' stroke-dasharray="6 4"' if dash else ""
        s.p.append(f'<line x1="{x1}" y1="{y1}" x2="{x2}" y2="{y2}" class="s-{c}" '
                   f'stroke-width="{sw}" marker-end="url(#a-{c})"{d}/>')

    def line(s, x1, y1, x2, y2, c="ink", sw=1.5):
        s.p.append(f'<line x1="{x1}" y1="{y1}" x2="{x2}" y2="{y2}" class="s-{c}" stroke-width="{sw}"/>')

    def svg(s, title):
        m = "".join(f'<marker id="a-{k}" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" '
                    f'markerHeight="7" orient="auto"><path d="M0,0L10,5L0,10z" class="f-{k}"/></marker>'
                    for k in ARROWS)
        return (f'<svg xmlns="http://www.w3.org/2000/svg" width="{s.w}" height="{s.h}" '
                f'viewBox="0 0 {s.w} {s.h}"><title>{escape(title)}</title>{CSS}<defs>{m}</defs>'
                + "".join(s.p) + "</svg>\n")




# ---------- The machine's stack: one figure per step, two states side by side ----------
SW, GAP, TOP, FS, RH = 380, 200, 70, 16, 36  # state width, gap, top, font size, row height
AA, AL = "answerAsk", "answerLookup"


def seg_height(seg):
    """Height that frames() takes for a Seg."""
    return sum(74 + seg_height(it[3]) + 10 if isinstance(it, tuple) else RH for it in seg)


def tag(f, x, y, t):
    """A constructor's name, small and grey, right-aligned at x."""
    f.text(x, y, t, FS - 3, "muted", anchor="end")


def frames(f, x, y, w, seg, hot, g=None):
    """Draw a Seg top-down at (x, y), width w, each frame tagged with its constructor. A frame is a
    name (Seg.bind) or ("resume", kont, handler, saved Seg) (Seg.resume), drawn as a box that holds
    its saved Seg. hot: draw the frames orange. Records top-level frames and saved Segs in g."""
    for it in seg:
        if isinstance(it, tuple):
            _, kont, hd, saved = it
            h = 74 + seg_height(saved) + 6
            f.box(x, y, w, h, "key-bg", "key", 2)
            f.text(x + 12, y + 22, "Seg.resume", FS - 1, "key", anchor="start", bold=True)
            f.text(x + w - 12, y + 22, "kont = " + kont, FS - 1, "key", anchor="end")
            f.text(x + 12, y + 46, "d = .interp " + hd, FS - 1, "hd", anchor="start", bold=True)
            f.text(x + 12, y + 68, "s =", FS - 1, "key", anchor="start")
            frames(f, x + 14, y + 74, w - 28, saved, True)
            if g is not None:
                g["seg"].append((y, y + h))
                g.setdefault("saved", []).append((y + 74, y + 74 + seg_height(saved) - 4))
            y += h + 4
        else:
            f.box(x, y, w, RH - 4, "key-bg" if hot else "paper", "key" if hot else "ink", 1.3)
            f.text(x + 12, y + RH - 14, "f = " + it, FS, "key" if hot else "ink", anchor="start")
            tag(f, x + w - 10, y + RH - 14, "Seg.bind")
            if g is not None:
                g["seg"].append((y, y + RH - 4))
            y += RH
    return y


def snap(f, x, y, step, c, seg, rest, hi=()):
    """One state. seg: see frames(); rest: [(handler, [frames])]; hi: names drawn orange
    ("seg" for the whole Seg). Returns the geometry, for the arrows."""
    g = {"seg": [], "rest": []}
    f.text(x, y, step, FS, "ink", anchor="start", bold=True)
    y += 12
    f.box(x, y, SW, RH, "code-bg", "code", 2)
    f.text(x - 10, y + RH - 12, "code", FS - 2, "muted", anchor="end")
    f.text(x + 12, y + RH - 11, c, FS, "code", anchor="start")
    y += RH + 14
    y0 = y
    f.text(x - 10, y + RH - 12, "Seg", FS - 2, "muted", anchor="end")

    def empty(y, t):
        f.box(x, y, SW, RH - 4, "paper", "grey", 1.2, dash=True)
        f.text(x + SW / 2, y + RH - 14, t + "  (empty)", FS - 2, "grey")
        return y + RH

    if not seg:
        y = empty(y, "Seg.nil")
    else:
        y = frames(f, x, y, SW, seg, "seg" in hi or any(n in hi for n in seg if isinstance(n, str)), g)
    g["segall"] = (y0, y - 4)
    f.line(x - 4, y + 1, x + SW + 4, y + 1, "ink", 2.2)
    f.line(x - 4, y + 7, x + SW + 4, y + 7, "ink", 2.2)
    y += 14
    f.text(x - 10, y + RH - 12, "Rest", FS - 2, "muted", anchor="end")
    if not rest:
        y = empty(y, "Rest.nil")
    for hd, fr in rest:
        b0 = y
        f.box(x, y, SW, RH - 4, "hd-bg", "hd", 2.4 if hd in hi else 1.5)
        f.text(x + 12, y + RH - 14, "d = .interp " + hd, FS, "hd", anchor="start", bold=True)
        tag(f, x + SW - 10, y + RH - 14, "Rest.cons")
        y += RH
        hot = any(n in hi for n in fr)
        y = frames(f, x + 28, y, SW - 28, fr, hot)
        g["rest"].append((b0, y - 4))
    g["bottom"] = y
    return g


def region(g, k):
    """'seg' = the whole Seg, 'seg0' = its first frame, 'rest0' = the first handler block."""
    a, b = g["segall"] if k == "seg" else g[k[:-1]][int(k[-1])]
    return (a + b) / 2


RULES = {
    "bind": "| ⟨.bind c f, s, r⟩ => .inr ⟨c, .bind f s, r⟩",
    "pop": "| ⟨.ret v, .bind f s, r⟩ => .inr ⟨f v, s, r⟩",
    "enter": "| ⟨.interp h c, s, r⟩ => .inr ⟨c, .nil, .cons (.interp h) s r⟩",
    "event": "| ⟨.vis i k, s, .cons (.interp h) s' r⟩ => .inr ⟨h i, .resume k s (.interp h) s', r⟩",
    "answer": "| ⟨.ret v, .resume kont s0 d s, r⟩ => .inl (.skip ⟨kont v, s0, .cons d s r⟩)",
    "leave": "| ⟨.ret v, .nil, .cons _ s r⟩ => .inr ⟨.ret v, s, r⟩",
}
MONO = "ui-monospace, 'DejaVu Sans Mono', Menlo, monospace"


def mono(f, x, y, ls, c="ink", size=FS - 1, gap=21):
    """Monospace lines; a line starting with "!" is drawn orange (what differs)."""
    for i, t in enumerate(ls):
        hot = t.startswith("!")
        f.p.append(f'<text x="{x}" y="{y + i * gap}" font-family="{MONO}" font-size="{size}" '
                   f'xml:space="preserve" class="f-{"key" if hot else c}">{escape(" " + t[1:] if hot else t)}</text>')


def pair(title, a, b, note, moves=None, rule=None, sems=None):
    """Two states and the step between them; moves: (from, to) regions to draw arrows between;
    rule: the key of the St.adm arm this step uses, printed at the bottom;
    sems: (lines of a's St.sem, verdict lines, lines of b's St.sem), printed under the states."""
    f = Fig(80 + 2 * SW + GAP, 0)
    f.text(20, 30, title, 19, anchor="start", bold=True)
    x1, x2 = 70, 70 + SW + GAP
    ga, gb = snap(f, x1, TOP, *a), snap(f, x2, TOP, *b)
    f.lines(x1 + SW + GAP / 2 - 22, TOP + 8, note, FS - 1, "key", gap=19)
    for s, d in moves or [(None, None)]:
        y1 = region(ga, s) if s else TOP + 86
        y2 = region(gb, d) if d else TOP + 86
        f.arrow(x1 + SW + 10, y1, x2 - 52, y2, "key", sw=2.6)
    f.h = max(ga["bottom"], gb["bottom"]) + 24
    if sems:
        la, verdict, lb = sems
        y = f.h + 4
        for lab, ls in ((a[0], la), (None, verdict), (b[0], lb)):
            if lab is None:
                f.lines(40, y + 20, verdict, FS, "tree", anchor="start", gap=22, bold=True)
                y += 22 * len(verdict) + 14
                continue
            h = 16 + 21 * len(ls)
            f.box(20, y, f.w - 40, h, "paper", "grey", 1.2)
            f.text(34, y + 24, "St.sem " + lab, FS - 2, "muted", anchor="start", bold=True)
            mono(f, 160, y + 24, ls)
            y += h + 10
        f.h = y + 6
    if rule:
        ls = ["St.adm     " + RULES[rule]] + (["adm_sound  " + SOUND[rule]] if sems else [])
        y = f.h + 8
        f.box(20, y - 4, f.w - 40, 16 + 24 * len(ls), "grey-bg", "grey", 1)
        mono(f, 34, y + 21, ls, size=FS - 2, gap=24)
        f.h = y + 24 + 24 * len(ls)
    return f.svg(title)


SOUND = {  # the arm of adm_sound's proof for each rule
    "bind": "| ⟨.bind c f, s, r⟩ => rfl",
    "enter": "| ⟨.interp h c, s, r⟩ => rfl",
    "event": "| ⟨.vis i k, s, .cons (.interp h) s' r⟩ => by simp only [St.sem, …, Seg.sem_vis, Handler.sem_vis, …]",
    "leave": "| ⟨.ret v, .nil, .cons d s r⟩ => by simp only [St.sem, …, Handler.sem_ret]",
    "answer": "| ⟨.ret v, .resume kont s0 d s, r⟩ => ⟨r.extraTaus, … Seg.sem_tau1, ← Rest.sem_tau1⟩",
}


S = {
    # §1: ret and bind only
    "b0": ("", "(ret 1 >>= inc) >>= times10", [], []),
    "b1": ("", "ret 1 >>= inc", ["times10"], [], ("times10",)),
    "b2": ("", "ret 1", ["inc", "times10"], [], ("inc",)),
    "b3": ("", "inc 1  =  ret 2", ["times10"], []),
    # §4: two handlers
    "0": ("①", "program", [], []),
    "0b": ("②", "interp answerLookup (…)", ["times10", "sub1"], [], ("times10", "sub1")),
    "1": ("③", "interp answerAsk (…) >>= add100 >>= triple", [], [(AL, ["times10", "sub1"])],
          ("times10", "sub1")),
    "1b": ("④", "interp answerAsk (…)", ["add100", "triple"], [(AL, ["times10", "sub1"])],
           ("add100", "triple")),
    "2": ("⑤", "vis Ask ret >>= inc >>= double >>= add5", [],
          [(AA, ["add100", "triple"]), (AL, ["times10", "sub1"])], ("add100", "triple")),
    "3": ("⑥", "vis Ask ret", ["inc", "double", "add5"],
          [(AA, ["add100", "triple"]), (AL, ["times10", "sub1"])], ("inc", "double", "add5")),
}
R1 = ("resume", "ret", AA, ["inc", "double", "add5"])
S["4"] = ("⑦", "answerAsk Ask  =  vis Lookup ret", [R1, "add100", "triple"], [(AL, ["times10", "sub1"])],
          ("seg",))
S["5"] = ("⑧", "answerLookup Lookup  =  ret 30",
          [("resume", "ret", AL, [R1, "add100", "triple"]), "times10", "sub1"], [], ("times10", "sub1"))
S["6"] = ("⑨", "ret 30", [R1, "add100", "triple"], [(AL, ["times10", "sub1"])], ("seg", AL, "times10"))
S["7"] = ("⑩", "ret 30", ["inc", "double", "add5"],
          [(AA, ["add100", "triple"]), (AL, ["times10", "sub1"])], ("seg", AA, "add100"))
S["8"] = ("⑪", "ret 67", [], [(AA, ["add100", "triple"]), (AL, ["times10", "sub1"])], (AA,))
S["9"] = ("⑫", "ret 67", ["add100", "triple"], [(AL, ["times10", "sub1"])], ("add100", "triple"))
S["10"] = ("⑬", "ret 501", [], [(AL, ["times10", "sub1"])], (AL,))
S["11"] = ("⑭", "ret 501", ["times10", "sub1"], [], ("times10", "sub1"))

STEPS = [  # file name, title, from, to, note, arrows
    ("bind-push", "x >>= f: push f, run x", "b0", "b1", ["bind"], None, "bind"),
    ("bind-pop", "ret v: pop f, run f v", "b2", "b3", ["value 1"], None, "pop"),
    ("enter-1", "① → ②: two binds push two frames", "0", "0b", ["bind", "bind"], None, "bind"),
    ("enter-2", "② → ③: entering a handler moves the whole Seg into the Rest",
     "0b", "1", ["enter", AL], [("seg", "rest0")], "enter"),
    ("enter-3", "④ → ⑤: the same, one handler deeper", "1b", "2", ["enter", AA], [("seg", "rest0")], "enter"),
    ("enter-4", "⑤ → ⑥: three binds", "2", "3", ["bind ×3"], None, "bind"),
    ("event-1", "⑥ → ⑦: an event saves the whole Seg, and the handler, in a resume frame",
     "3", "4", ["Ask"], [("seg", "saved0"), ("rest0", "seg1")], "event"),
    ("event-2", "⑦ → ⑧: the same one level out: ⑧'s saved Seg is ⑦'s whole Seg",
     "4", "5", ["Lookup"], [("seg", "saved0"), ("rest0", "seg1")], "event"),
    ("answer-1", "⑧ → ⑨: the value reaches the resume frame: its saved Seg comes back",
     "5", "6", ["30"], [("saved0", "seg"), ("seg1", "rest0")], "answer"),
    ("answer-2", "⑨ → ⑩: and the inner one: back to ⑥'s stack",
     "6", "7", ["30"], [("saved0", "seg"), ("seg1", "rest0")], "answer"),
    ("leave-1", "⑪ → ⑫: a value meets an empty Seg: the Rest's head moves back up",
     "8", "9", ["leave", AA], [("rest0", "seg")], "leave"),
    ("leave-2", "⑬ → ⑭: the same for the outer handler", "10", "11", ["leave", AL], [("rest0", "seg")], "leave"),
]

for _n, _t, _a, _b, _note, _mv, _r in STEPS:
    globals()["fig_m_" + _n.replace("-", "_")] = (
        lambda t=_t, a=_a, b=_b, note=_note, mv=_mv, r=_r: pair(t, S[a], S[b], note, mv, r))


# ---------- proof.md: what each state stands for ----------
P6 = ["interp answerLookup (",
      "  interp answerAsk (vis Ask ret >>= inc >>= double >>= add5)",
      "  >>= add100 >>= triple",
      ") >>= times10 >>= sub1"]
PROOF = [  # file name, title, from, to, note, arrows, rule, (sem from, verdict, sem to)
    ("p-enter", "② → ③: the tree is the same", "0b", "1", ["enter", AL], [("seg", "rest0")], "enter",
     (P6, ["=   letter for letter: Rest.sem puts the handler and its frames back"], P6)),
    ("p-bind", "⑤ → ⑥: the tree is the same", "2", "3", ["bind ×3"], None, "bind",
     (P6, ["=   letter for letter: Seg.sem puts the binds back"], P6)),
    ("p-event", "⑥ → ⑦: the same tree, by one equation of interp", "3", "4", ["Ask"],
     [("seg", "saved0"), ("rest0", "seg1")], "event",
     (["interp answerLookup (",
       "! interp answerAsk (vis Ask ret >>= inc >>= double >>= add5)",
       "  >>= add100 >>= triple",
       ") >>= times10 >>= sub1"],
      ["=   Seg.sem_vis: the binds go under vis Ask",
       "    Handler.sem_vis: interp h (vis i k) = h i >>= fun o => τ (interp h (k o))"],
      ["interp answerLookup (",
       "! (answerAsk Ask >>= fun o =>",
       "!     τ (interp answerAsk (ret o >>= inc >>= double >>= add5)))",
       "  >>= add100 >>= triple",
       ") >>= times10 >>= sub1"])),
    ("p-answer", "⑨ → ⑩: the tree loses two leading τ, so the step is .skip", "6", "7", ["30"],
     [("saved0", "seg"), ("seg1", "rest0")], "answer",
     (["interp answerLookup (",
       "! (ret 30 >>= fun o =>",
       "!     τ (interp answerAsk (ret o >>= inc >>= double >>= add5)))",
       "  >>= add100 >>= triple",
       ") >>= times10 >>= sub1"],
      ["=   τ τ (the tree below): ret 30 >>= f is f 30, which starts with τ,",
       "    and answerLookup doubles it (Handler.sem_tau1)"],
      ["interp answerLookup (",
       "! interp answerAsk (ret 30 >>= inc >>= double >>= add5)",
       "  >>= add100 >>= triple",
       ") >>= times10 >>= sub1"])),
    ("p-leave", "⑪ → ⑫: the same tree, by one equation of interp", "8", "9", ["leave", AA],
     [("rest0", "seg")], "leave",
     (["interp answerLookup (",
       "! interp answerAsk (ret 67)",
       "  >>= add100 >>= triple",
       ") >>= times10 >>= sub1"],
      ["=   Handler.sem_ret: a handler passes a result through, interp h (ret v) = ret v"],
      ["interp answerLookup (",
       "! ret 67",
       "  >>= add100 >>= triple",
       ") >>= times10 >>= sub1"])),
]
for _n, _t, _a, _b, _note, _mv, _r, _sm in PROOF:
    globals()["fig_" + _n.replace("-", "_")] = (
        lambda t=_t, a=_a, b=_b, note=_note, mv=_mv, r=_r, sm=_sm: pair(t, S[a], S[b], note, mv, r, sm))


def fig_p_sem():
    """St.sem puts the stack back around the code."""
    f = Fig(1100, 0)
    f.text(20, 30, "St.sem: put the stack back around the code, and you get a tree", 19,
           anchor="start", bold=True)
    g = snap(f, 70, TOP, *S["3"][:4])
    x = 70 + SW + 70
    f.text(x, TOP + 6, "St.sem ⑥  =  r.sem (s.sem c.den)", FS, "ink", anchor="start", bold=True)
    rows = [("interp answerLookup (", "hd", "Rest, 2nd block: its handler"),
            ("  interp answerAsk (", "hd", "Rest, 1st block: its handler"),
            ("    vis Ask ret", "code", "the code"),
            ("    >>= inc >>= double >>= add5", "key", "the Seg"),
            ("  ) >>= add100 >>= triple", "ink", "Rest, 1st block: its frames"),
            (") >>= times10 >>= sub1", "ink", "Rest, 2nd block: its frames")]
    for i, (t, c, lab) in enumerate(rows):
        y = TOP + 44 + i * 34
        mono(f, x, y, [t], c, FS)
        f.text(f.w - 20, y, lab, FS - 3, "muted", anchor="end")
    f.lines(x, TOP + 280, ["The program the machine was given, rebuilt from the stack."],
            FS - 1, "tree", anchor="start", bold=True)
    f.h = g["bottom"] + 24
    return f.svg("St.sem")


def fig_p_chain():
    """How the theorems combine into run_den."""
    f = Fig(1100, 300)
    f.text(20, 30, "From one step to the whole run", 19, anchor="start", bold=True)
    boxes = [(40, 70, "adm_sound", ["each step: .inr keeps the tree,", ".inl shows its first node"]),
             (40, 190, "adm_wf", ["the .inr steps", "cannot go on forever"]),
             (400, 130, "step_sound", ["St.step's output", "is the tree's first node"]),
             (740, 70, "run_sem", ["runSt st", "= CTree.run st.sem"]),
             (740, 190, "run_den", ["c.run = CTree.run c.den", "(st = ⟨c, .nil, .nil⟩)"])]
    for x, y, n, ls in boxes:
        f.box(x, y, 300, 90, "tree-bg", "tree", 1.8)
        f.text(x + 14, y + 26, n, FS, "tree", anchor="start", bold=True)
        f.lines(x + 14, y + 52, ls, FS - 2, "ink", anchor="start", gap=20)
    f.arrow(340, 115, 398, 160, "tree", sw=2.2)
    f.arrow(340, 235, 398, 200, "tree", sw=2.2)
    f.arrow(700, 175, 738, 120, "tree", sw=2.2)
    f.arrow(890, 160, 890, 188, "tree", sw=2.2)
    return f.svg("theorem chain")


def fig_p_path():
    """The run of machine.md: what the machine shows, against the tree c.den."""
    f = Fig(1240, 330)
    f.text(20, 30, "The run of machine.md: most steps are .inr; the .inl steps spell out the tree", 19,
           anchor="start", bold=True)
    xs = [130 + i * 76 for i in range(15)]
    y = 110
    f.text(20, y + 5, "machine", FS - 2, "muted", anchor="start")
    f.text(20, 247, "c.den", FS - 2, "muted", anchor="start")
    out = {7: (".skip", "τ"), 8: (".skip", "τ τ"), 13: (".ret 5009", "ret 5009")}
    for i in range(14):
        f.circle(xs[i], y, 17, "code-bg", "code", 1.6)
        f.text(xs[i], y + 5, "①②③④⑤⑥⑦⑧⑨⑩⑪⑫⑬⑭"[i], FS - 1, "code")
        hot = i in out
        f.arrow(xs[i] + 19, y, xs[i + 1] - 19, y, "key" if hot else "grey", sw=2.6 if hot else 1.4)
    for i, (o, node) in out.items():
        x = (xs[i] + xs[i + 1]) / 2
        f.text(x, y - 28, o, FS - 2, "key", bold=True)
        f.line(x, y + 8, x, 222, "key", 1.2)
        w = 36 + 10 * len(node)
        f.box(x - w / 2, 224, w, 34, "tree-bg", "tree", 1.8)
        f.text(x, 247, node, FS, "tree", bold=True)
    f.lines(130, 300, ["grey: .inr, the stack moves and the tree stays.   orange: .inl, the next piece of the tree.",
                       "The whole program's tree is τ τ τ ret 5009: the τs the handlers add, then the result."],
            FS - 2, "ink", anchor="start", gap=20)
    return f.svg("the run against the tree")

if __name__ == "__main__":
    out = sys.argv[1]
    os.makedirs(out, exist_ok=True)
    for n, fn in list(globals().items()):
        if n.startswith("fig_") and (len(sys.argv) < 3 or n[4:] in sys.argv[2:]):
            p = os.path.join(out, n[4:].replace("_", "-") + ".svg")
            open(p, "w").write(fn())
            print(p)
