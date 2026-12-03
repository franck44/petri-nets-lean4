/-
Copyright (c) 2026 Franck Cassez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Franck Cassez
-/

module

public import PetriNets.KarpMiller

/-!
# Rendering Karp–Miller trees

Provides printable and Graphviz DOT views of finite
Karp–Miller trees. It is separate from the construction and its proofs: users
who only need the formalised algorithm do not need to import the rendering
code.
-/

@[expose] public section

namespace PetriNet.KarpMiller

variable {P T : Type*}
variable [FinEnum P]

/-- A printable view of a Karp–Miller tree.

Markings are functions and therefore cannot be printed directly. This view
replaces each marking by the finite list of its place/value pairs and omits
the branch history used internally by the algorithm. -/
inductive KarpMillerTree.View (P T : Type*) where
  | node (marking : List (P × String))
      (children : List (T × KarpMillerTree.View P T))
  deriving Repr

/-- Render a token count, using `ω` for the top element. -/
def omegaValueToString (n : ℕ∞) : String :=
  if n = ⊤ then "ω" else toString (n.untopD 0)

mutual
  /-- Convert a Karp–Miller tree to its printable view. -/
  def KarpMillerTree.toView :
      KarpMillerTree P T → KarpMillerTree.View P T
    | .node rootMarking children =>
        .node
          ((FinEnum.toList P).map fun p =>
            (p, omegaValueToString (rootMarking p)))
          (KarpMillerTree.childrenToViews children)

  /-- Convert a list of labelled child trees to printable views. -/
  def KarpMillerTree.childrenToViews :
      List (T × KarpMillerTree P T) →
        List (T × KarpMillerTree.View P T)
    | [] => []
    | (t, tree) :: children =>
        (t, tree.toView) :: KarpMillerTree.childrenToViews children
end

/-- Render the marking at a tree node as a vector in place enumeration order. -/
def KarpMillerTree.markingDotLabel
    (m : OmegaMarking P) : String :=
  let values := (FinEnum.toList P).map fun p => omegaValueToString (m p)
  s!"({String.intercalate ", " values})"

mutual
  /-- Generate the DOT statements for a tree and return the next unused node
  identifier. -/
  def KarpMillerTree.toDotLines [ToString T]
      (tree : KarpMillerTree P T) (id : ℕ) : ℕ × List String :=
    match tree with
    | .node rootMarking children =>
        let nodeLine :=
          s!"  n{id} [label=\"{KarpMillerTree.markingDotLabel rootMarking}\"];"
        let result := KarpMillerTree.childrenToDotLines children id (id + 1)
        (result.1, nodeLine :: result.2)

  /-- Generate DOT edges and subtrees for a list of labelled children. -/
  def KarpMillerTree.childrenToDotLines [ToString T]
      (children : List (T × KarpMillerTree P T))
      (parentId nextId : ℕ) : ℕ × List String :=
    match children with
    | [] => (nextId, [])
    | (t, tree) :: rest =>
        let childId := nextId
        let childResult := tree.toDotLines childId
        let restResult :=
          KarpMillerTree.childrenToDotLines rest parentId childResult.1
        let edgeLine :=
          s!"  n{parentId} -> n{childId} [label=\"{toString t}\"];"
        (restResult.1, edgeLine :: childResult.2 ++ restResult.2)
end

/-- Export a Karp–Miller tree as Graphviz DOT with the place order and initial node labelled. -/
def KarpMillerTree.toDot [ToString P] [ToString T]
    (tree : KarpMillerTree P T) : String :=
  let lines := (tree.toDotLines 0).2
  let places := (FinEnum.toList P).map fun p =>
    (((toString p).replace "\\" "\\\\").replace "\"" "\\\"").replace "\n" "\\n"
  let placeOrder := String.intercalate ", " places
  String.intercalate "\n" <|
    ["digraph KarpMiller {", "  rankdir=TD;", "  node [shape=box];",
      s!"  label=\"Place order: ({placeOrder})\";",
      "  n0 [xlabel=\"initial\", style=filled, fillcolor=\"#dbeafe\"];"] ++
      lines ++ ["}"]

end PetriNet.KarpMiller
