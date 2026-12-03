/-
Copyright (c) 2026 Franck Cassez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Franck Cassez
-/

module

public import PetriNets.Basic

/-!
# Rendering weighted P/T nets

Provides Graphviz DOT visualisation of a weighted P/T net at a given marking.
Circles represent places and boxes represent transitions. Directed arcs show
token consumption and production.
-/

public section

namespace PetriNet

private def escapeDotLabel (label : String) : String :=
  (((label.replace "\\" "\\\\").replace "\"" "\\\"").replace "\r" "\\n").replace "\n" "\\n"

/-- Render a weighted net and its marking as Graphviz DOT.

Empty places have a blank label. Places with up to five tokens show one dot
per token, and larger markings show the token count. Each arc is labelled
with its weight. -/
def WeightedNet.toDot {P T : Type*} [FinEnum P] [FinEnum T] [ToString P] [ToString T]
    (net : WeightedNet P T) (marking : Marking P) : String := Id.run do
  let places := (FinEnum.toList P).zipIdx 1
  let transitions := (FinEnum.toList T).zipIdx 1
  let mut lines := #[
    "digraph PetriNet {",
    "  rankdir=LR;",
    "  node [fontname=\"Helvetica,Arial,sans-serif\"];"
  ]
  for (p, i) in places do
    let count := marking p
    let tokens := if count ≤ 3 then String.ofList (List.replicate count '●') else toString count
    lines := lines.push
      s!"  p{i} [shape=circle, style=filled, fillcolor=\"#dbeafe\", color=\"#3b82f6\", fontcolor=\"#2563eb\", label=\"{tokens}\", xlabel=\"{escapeDotLabel (toString p)}\", width=0.6];"
  for (t, j) in transitions do
    let name := escapeDotLabel (toString t)
    lines := lines.push
      s!"  t{j} [shape=box, style=filled, fillcolor=\"#1e293b\", fontcolor=white, label=\"{name}\"];"
  for (p, i) in places do
    for (t, j) in transitions do
      let pre := net.pre p t
      let post := net.post p t
      if pre > 0 then
        lines := lines.push s!"  p{i} -> t{j} [label=\"{pre}\"];"
      if post > 0 then
        lines := lines.push s!"  t{j} -> p{i} [label=\"{post}\"];"
  return String.intercalate "\n" (lines.push "}").toList

end PetriNet
