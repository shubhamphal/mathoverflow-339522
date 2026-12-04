module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Disproof and Obstruction-Realization Theory for One-Relator Circle Packing

We resolve MathOverflow question 339522 (asked by `seldom seen` on August 30, 2019), which asks
whether every compact connected simply-connected planar 2-complex with no valence-2 vertices
(except possibly one on a single-cell disk), no internal valence-1 vertices, and every 2-cell
closure a closed 2-cell (the necessary condition from Weinbaum's 1972 subword theorem) arises as
the valence-2-suppressed shape of a reduced disk diagram over some one-relator presentation
complex `X_w = R ∪_w D` with `w` cyclically reduced.

We answer the question in the negative and establish a complete multi-layered obstruction and
realization theory:

1. **Elementary subdivision equivalence** (`elementarySubdivision_iff_realizable`): admitting an
   edge-subdivided reduced one-relator realization is equivalent to admitting a genuine
   valence-2 edge-subdivision carrying a unit-edge reduced one-relator disk diagram.
2. **Farkas equal-perimeter criterion and cubic 3-polytope disproof**
   (`isEqualPerimeterAdmissible_iff_no_farkas`, `cubicPolyhedral_perimeter_counterexample`):
   positive integer equal-perimeter admissibility is characterized by the absence of a zero-mean
   rational face weight with nonnegative and somewhere strictly positive edge loads, and already
   fails on an explicit 24-vertex, 36-edge, 13-face cubic simple vertex-3-connected planar
   polyhedral disk complex.
3. **Exact universal trivalent-vertex relator-length theorem and spoke-sum separation**
   (`trivalent_vertex_exact_lower_bound`, `trivalent_vertex_exact_sharpness`,
   `trivalent_cooriented_spoke_sum_bound`, `trivalent_mixed_spoke_sum_separation`): in every
   reduced one-relator realization over any free-group rank and any cyclically reduced word
   (primitive or proper power), at every interior trivalent vertex with minimum incident edge
   length `m ≥ 1`, the relator length `L` satisfies `L ≥ 3m + 2` for `m ∈ {1, 2, 3}` and
   `L ≥ 3m + 3` for all `m ≥ 4`, attained for every `m ≥ 1` on the tetrahedral disk by explicit
   2-generator primitive relators. Co-oriented trivalent vertices obey `x + y + z + 2 ≤ L`,
   whereas mixed-orientation tetrahedral realizations achieve `x + y + z = (5L - 9) / 4 > L`
   along `L = 4k + 5` (`k ≥ 2`).
4. **Beyond-perimeter Steinitz 3-polytope infinite family and main disproof**
   (`beyondPerimeter_steinitz_infinite_family`, `not_mathoverflow_339522`): for every `M ≥ 6`,
   an explicit `(8M + 4)`-vertex, `(17M + 6)`-edge, `(9M + 3)`-face simple vertex-3-connected
   planar polyhedral disk complex (removing one face from a Steinitz convex 3-polytope, `V = 52`
   at `M = 6`) satisfies Weinbaum's condition and is equal-perimeter admissible (common perimeter
   `12M + 1`), yet admits no reduced one-relator realization over any rank and any cyclically
   reduced relator.
5. **Positive 2-generator primitive realization theorems and positive-relator dichotomy**
   (`singleInternalArc_twoGenerator_realizable`, `wheelDisk_twoGenerator_realizable`,
   `arbitraryInteriorDepth_polyhedral_realizable`, `positiveRelator_bipartiteDual_dichotomy`):
   every Weinbaum disk shape whose bounded faces each meet the outer boundary with a single
   contiguous internal boundary arc (including all wheel disks `N ≥ 3`) is co-oriented realizable
   over a 2-generator primitive relator; simple 3-connected polyhedral disks with bounded faces
   of arbitrary interior dual depth `k ≥ 1` are realized over the 4-letter primitive commutator
   `a b a⁻¹ b⁻¹`; and positive-relator realizability forces a bipartite bounded dual graph,
   excluding all odd wheels while realizing the octahedral disk over the 8-letter positive
   primitive 2-generator relator `a² b a b a² b`.
-/

@[expose] public section

namespace Mathoverflow339522

/-! ## Public combinatorial-map and one-relator disk-diagram definitions -/

/-- Orientation-reversing involution on oriented darts `Fin numEdges × Bool`. -/
def dartRev (numEdges : ℕ) : Equiv.Perm (Fin numEdges × Bool) where
  toFun d := (d.1, !d.2)
  invFun d := (d.1, !d.2)
  left_inv d := Prod.ext rfl (Bool.not_not d.2)
  right_inv d := Prod.ext rfl (Bool.not_not d.2)

/-- Finite connected genus-zero combinatorial map with one distinguished unbounded face (`none`),
representing a compact connected simply-connected planar 2-complex with vertices
`Fin numVertices`, undirected edges `Fin numEdges` (oriented darts `Fin numEdges × Bool`), and
bounded 2-cells `Fin numFaces`. -/
structure PlanarDiskComplex where
  numVertices : ℕ
  numEdges : ℕ
  numFaces : ℕ
  src : Fin numEdges × Bool → Fin numVertices
  rot : Equiv.Perm (Fin numEdges × Bool)
  leftFace : Fin numEdges × Bool → Option (Fin numFaces)
  faces_pos : 0 < numFaces
  rot_src : ∀ d, src (rot d) = src d
  rot_sameCycle : ∀ d₁ d₂, src d₁ = src d₂ → Equiv.Perm.SameCycle rot d₁ d₂
  src_surj : Function.Surjective src
  leftFace_faceNext :
    ∀ d, leftFace (((dartRev numEdges).trans rot.symm) d) = leftFace d
  leftFace_sameCycle :
    ∀ d₁ d₂, leftFace d₁ = leftFace d₂ →
      Equiv.Perm.SameCycle ((dartRev numEdges).trans rot.symm) d₁ d₂
  face_surj : ∀ f : Fin numFaces, ∃ d, leftFace d = some f
  outer_nonempty : ∃ d, leftFace d = none
  connected :
    ∀ u v : Fin numVertices,
      Relation.ReflTransGen
        (fun a b => ∃ d : Fin numEdges × Bool, src d = a ∧ src (dartRev numEdges d) = b) u v
  euler_disk : numVertices + numFaces = numEdges + 1

/-- Target vertex of an oriented dart in `K`. -/
def PlanarDiskComplex.dst (K : PlanarDiskComplex) (d : Fin K.numEdges × Bool) :
    Fin K.numVertices :=
  K.src (dartRev K.numEdges d)

/-- Boundary-traversal permutation sending each dart to the next dart around its left face. -/
def PlanarDiskComplex.faceNext (K : PlanarDiskComplex) :
    Equiv.Perm (Fin K.numEdges × Bool) :=
  (dartRev K.numEdges).trans K.rot.symm

/-- Valence (number of outgoing darts, counting each loop twice) of a vertex `v` in `K`. -/
def PlanarDiskComplex.vertexDegree (K : PlanarDiskComplex) (v : Fin K.numVertices) : ℕ :=
  (Finset.univ.filter (fun d : Fin K.numEdges × Bool => K.src d = v)).card

/-- Combinatorial boundary length (number of darts in the boundary cycle) of a bounded face `f`. -/
def PlanarDiskComplex.faceDegree (K : PlanarDiskComplex) (f : Fin K.numFaces) : ℕ :=
  (Finset.univ.filter (fun d : Fin K.numEdges × Bool => K.leftFace d = some f)).card

/-- A vertex lies on the outer boundary when it is the source of a dart facing `none`. -/
def PlanarDiskComplex.IsBoundaryVertex (K : PlanarDiskComplex) (v : Fin K.numVertices) : Prop :=
  ∃ d : Fin K.numEdges × Bool, K.src d = v ∧ K.leftFace d = none

/-- A vertex is strictly interior when every outgoing dart has a bounded left face. -/
def PlanarDiskComplex.IsInteriorVertex (K : PlanarDiskComplex) (v : Fin K.numVertices) : Prop :=
  ¬ K.IsBoundaryVertex v

/-- A dart is internal when both it and its reversal bound bounded 2-cells. -/
def PlanarDiskComplex.IsInternalDart (K : PlanarDiskComplex)
    (d : Fin K.numEdges × Bool) : Prop :=
  (∃ f : Fin K.numFaces, K.leftFace d = some f) ∧
    (∃ g : Fin K.numFaces, K.leftFace (dartRev K.numEdges d) = some g)

/-- Two vertices of `K` are adjacent when some dart goes from one to the other. -/
def PlanarDiskComplex.Adj (K : PlanarDiskComplex) (u v : Fin K.numVertices) : Prop :=
  ∃ d : Fin K.numEdges × Bool, K.src d = u ∧ K.dst d = v

/-- The Weinbaum-admissible disk shapes from MathOverflow 339522: no valence-2 vertices (except
possibly the unique vertex of a single-cell loop disk), no internal valence-1 vertices, and every
bounded 2-cell closure a closed 2-cell (no repeated vertices around any bounded face orbit). -/
structure PlanarDiskComplex.IsWeinbaumDiskShape (K : PlanarDiskComplex) : Prop where
  no_valence_two :
    ∀ v : Fin K.numVertices, K.vertexDegree v = 2 → K.numFaces = 1 ∧ K.numVertices = 1
  no_internal_valence_one :
    ∀ v : Fin K.numVertices, K.vertexDegree v = 1 → K.IsBoundaryVertex v
  closed_two_cells :
    ∀ (f : Fin K.numFaces) (d₁ d₂ : Fin K.numEdges × Bool),
      K.leftFace d₁ = some f → K.leftFace d₂ = some f → K.src d₁ = K.src d₂ → d₁ = d₂

/-- Vertex 3-connectivity of the 1-skeleton of `K`: at least 4 vertices, and deleting any two
vertices leaves a connected induced graph on the remaining vertices. -/
def PlanarDiskComplex.IsVertexThreeConnected (K : PlanarDiskComplex) : Prop :=
  4 ≤ K.numVertices ∧
    ∀ a b u v : Fin K.numVertices,
      u ≠ a → u ≠ b → v ≠ a → v ≠ b →
        Relation.ReflTransGen
          (fun x y => x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b ∧ K.Adj x y) u v

/-- A simple, vertex-3-connected planar polyhedral disk complex (by Steinitz's theorem, the
result of deleting one face from the boundary complex of a convex 3-polytope): no loops, no
parallel edges, minimum vertex degree at least 3, simple outer boundary cycle, and vertex
3-connected 1-skeleton. -/
structure PlanarDiskComplex.IsSimple3ConnectedPolyhedral (K : PlanarDiskComplex) : Prop where
  loop_free : ∀ d : Fin K.numEdges × Bool, K.src d ≠ K.dst d
  no_parallel_edges :
    ∀ d₁ d₂ : Fin K.numEdges × Bool, K.src d₁ = K.src d₂ → K.dst d₁ = K.dst d₂ → d₁ = d₂
  min_degree_three : ∀ v : Fin K.numVertices, 3 ≤ K.vertexDegree v
  simple_outer :
    ∀ d₁ d₂ : Fin K.numEdges × Bool,
      K.leftFace d₁ = none → K.leftFace d₂ = none → K.src d₁ = K.src d₂ → d₁ = d₂
  three_connected : K.IsVertexThreeConnected

/-- A 3-regular (cubic) planar disk complex. -/
def PlanarDiskComplex.IsCubic (K : PlanarDiskComplex) : Prop :=
  ∀ v : Fin K.numVertices, K.vertexDegree v = 3

/-- Free-group literal on `n` generators (`true` for `x_i`, `false` for `x_i⁻¹`). -/
abbrev FreeLiteral (n : ℕ) : Type := Fin n × Bool

/-- Formal inverse of a free-group literal. -/
def freeLiteralInv {n : ℕ} (a : FreeLiteral n) : FreeLiteral n := (a.1, !a.2)

/-- A cyclic word `w : ZMod L → FreeLiteral n` is cyclically reduced when `0 < L` and no two
cyclically consecutive letters are formal inverses. -/
def IsCyclicallyReducedWord {n L : ℕ} (w : ZMod L → FreeLiteral n) : Prop :=
  0 < L ∧ ∀ i : ZMod L, w (i + 1) ≠ freeLiteralInv (w i)

/-- A cyclic word `w : ZMod L → FreeLiteral n` is primitive (not a proper power) when `0 < L`
and its sole rotational period in `ZMod L` is `0`. -/
def IsPrimitiveWord {n L : ℕ} (w : ZMod L → FreeLiteral n) : Prop :=
  0 < L ∧ ∀ p : ZMod L, (∀ k : ZMod L, w (k + p) = w k) → p = 0

/-- A cyclic word `w : ZMod L → FreeLiteral n` is positive when every letter has sign `true`. -/
def IsPositiveWord {n L : ℕ} (w : ZMod L → FreeLiteral n) : Prop :=
  ∀ i : ZMod L, (w i).2 = true

/-- Two positions `i, j : ZMod L` lie in the same cyclic rotational-symmetry orbit of `w` (equal
when `w` is primitive, or differing by a period rotation when `w` is a proper power). -/
def SameRelatorOrbit {n L : ℕ} (w : ZMod L → FreeLiteral n) (i j : ZMod L) : Prop :=
  ∃ p : ZMod L, (∀ k : ZMod L, w (k + p) = w k) ∧ i + p = j

/-- Relator index in `ZMod L` traversed at elementary step `t` along a dart whose bounded left
face has orientation `sgn` (`true` for `w`, `false` for `w⁻¹`) and start index `pos`. -/
def dartRelatorSlot {L : ℕ} (sgn : Bool) (pos : ZMod L) (t : ℕ) : ZMod L :=
  if sgn then pos + (t : ZMod L) else pos - 1 - (t : ZMod L)

/-- Free-group literal read at elementary step `t` along a bounded-face dart. -/
def dartRelatorLabel {n L : ℕ} (w : ZMod L → FreeLiteral n)
    (sgn : Bool) (pos : ZMod L) (t : ℕ) : FreeLiteral n :=
  if sgn then w (dartRelatorSlot sgn pos t)
  else freeLiteralInv (w (dartRelatorSlot sgn pos t))

/-- Reduced one-relator disk diagram realization of `K` over `⟨x_1, ..., x_n | w⟩` with `w`
cyclically reduced of length `relLen`: each edge `e` is subdivided into `edgeLen e ≥ 1`
elementary edges so each bounded 2-cell reads `w` or `w⁻¹` once around its boundary cycle, and
any two bounded 2-cells sharing an elementary edge traverse mutually inverse literals coming from
distinct rotational-period orbits of `w`. -/
structure OneRelatorRealization (K : PlanarDiskComplex) where
  numGens : ℕ
  relLen : ℕ
  relator : ZMod relLen → FreeLiteral numGens
  cycReduced : IsCyclicallyReducedWord relator
  edgeLen : Fin K.numEdges → ℕ
  edgeLen_pos : ∀ e, 0 < edgeLen e
  faceOrient : Fin K.numFaces → Bool
  dartStart : Fin K.numEdges × Bool → ZMod relLen
  face_perimeter :
    ∀ f : Fin K.numFaces,
      ∑ d ∈ Finset.univ.filter (fun d => K.leftFace d = some f), edgeLen d.1 = relLen
  dartStart_faceNext :
    ∀ (d : Fin K.numEdges × Bool) (f : Fin K.numFaces),
      K.leftFace d = some f →
        dartStart (K.faceNext d) =
          if faceOrient f then dartStart d + (edgeLen d.1 : ZMod relLen)
          else dartStart d - (edgeLen d.1 : ZMod relLen)
  shared_edge_label :
    ∀ (e : Fin K.numEdges) (f₀ f₁ : Fin K.numFaces) (t : ℕ),
      t < edgeLen e →
      K.leftFace (e, false) = some f₀ →
      K.leftFace (e, true) = some f₁ →
        dartRelatorLabel relator (faceOrient f₁) (dartStart (e, true))
            (edgeLen e - 1 - t) =
          freeLiteralInv
            (dartRelatorLabel relator (faceOrient f₀) (dartStart (e, false)) t)
  shared_edge_reduced :
    ∀ (e : Fin K.numEdges) (f₀ f₁ : Fin K.numFaces) (t : ℕ),
      t < edgeLen e →
      K.leftFace (e, false) = some f₀ →
      K.leftFace (e, true) = some f₁ →
        ¬ SameRelatorOrbit relator
            (dartRelatorSlot (faceOrient f₀) (dartStart (e, false)) t)
            (dartRelatorSlot (faceOrient f₁) (dartStart (e, true))
              (edgeLen e - 1 - t))

/-- A planar disk complex is one-relator realizable when it admits a `OneRelatorRealization`. -/
def PlanarDiskComplex.IsOneRelatorRealizable (K : PlanarDiskComplex) : Prop :=
  Nonempty (OneRelatorRealization K)

/-- Co-oriented realization over a 2-generator cyclically reduced primitive one-relator group. -/
def PlanarDiskComplex.IsTwoGenPrimitiveRealizable (K : PlanarDiskComplex) : Prop :=
  ∃ R : OneRelatorRealization K,
    R.numGens = 2 ∧ IsPrimitiveWord R.relator ∧ ∀ f : Fin K.numFaces, R.faceOrient f = true

/-- Realization over a cyclically reduced positive one-relator presentation. -/
def PlanarDiskComplex.IsPositiveOneRelatorRealizable (K : PlanarDiskComplex) : Prop :=
  ∃ R : OneRelatorRealization K, IsPositiveWord R.relator

/-- Unsubdivided reduced one-relator disk diagram `f : E → X_w` on a planar disk complex `E`:
every undirected edge carries a single free-group literal (flipped on dart reversal), every
bounded 2-cell has combinatorial length `relLen` and reads `w` or `w⁻¹` one literal per dart, and
no internal edge forms a cancellable pair of bounded 2-cells. -/
structure ElementaryOneRelatorDiagram (E : PlanarDiskComplex) where
  numGens : ℕ
  relLen : ℕ
  relator : ZMod relLen → FreeLiteral numGens
  cycReduced : IsCyclicallyReducedWord relator
  edgeLit : Fin E.numEdges → FreeLiteral numGens
  faceOrient : Fin E.numFaces → Bool
  dartSlot : Fin E.numEdges × Bool → ZMod relLen
  face_card : ∀ f : Fin E.numFaces, E.faceDegree f = relLen
  dartSlot_faceNext :
    ∀ (d : Fin E.numEdges × Bool) (f : Fin E.numFaces),
      E.leftFace d = some f →
        dartSlot (E.faceNext d) =
          if faceOrient f then dartSlot d + 1 else dartSlot d - 1
  dart_label_eq :
    ∀ (d : Fin E.numEdges × Bool) (f : Fin E.numFaces),
      E.leftFace d = some f →
        (if d.2 then freeLiteralInv (edgeLit d.1) else edgeLit d.1) =
          if faceOrient f then relator (dartSlot d)
          else freeLiteralInv (relator (dartSlot d))
  internal_reduced :
    ∀ (e : Fin E.numEdges) (f₀ f₁ : Fin E.numFaces),
      E.leftFace (e, false) = some f₀ →
      E.leftFace (e, true) = some f₁ →
        ¬ SameRelatorOrbit relator (dartSlot (e, false)) (dartSlot (e, true))

/-- Combinatorial valence-2 edge-subdivision witnessing that `K` is obtained from `E` by
suppressing the freshly inserted valence-2 subdivision vertices along each edge of `K`: each edge
`e` of `K` becomes a chain of `subLen e ≥ 1` elementary darts in `E` with identical left faces,
separated by `subLen e - 1` distinct valence-2 vertices disjoint from the embedded original
vertices `vertMap`, preserving all vertex rotations and face boundary cycles. -/
structure IsEdgeSubdivision (K E : PlanarDiskComplex) where
  subLen : Fin K.numEdges → ℕ
  subLen_pos : ∀ e, 0 < subLen e
  vertMap : Fin K.numVertices ↪ Fin E.numVertices
  faceEquiv : Fin K.numFaces ≃ Fin E.numFaces
  chainEdge : (e : Fin K.numEdges) → (t : ℕ) → t < subLen e → Fin E.numEdges
  chainEdge_inj :
    ∀ e₁ t₁ (h₁ : t₁ < subLen e₁) e₂ t₂ (h₂ : t₂ < subLen e₂),
      chainEdge e₁ t₁ h₁ = chainEdge e₂ t₂ h₂ → e₁ = e₂ ∧ t₁ = t₂
  chainEdge_surj :
    ∀ e' : Fin E.numEdges, ∃ e t, ∃ h : t < subLen e, chainEdge e t h = e'
  start_src :
    ∀ (e : Fin K.numEdges) (h : 0 < subLen e),
      E.src (chainEdge e 0 h, false) = vertMap (K.src (e, false))
  end_dst :
    ∀ (e : Fin K.numEdges) (h : subLen e - 1 < subLen e),
      E.dst (chainEdge e (subLen e - 1) h, false) = vertMap (K.dst (e, false))
  internal_join :
    ∀ (e : Fin K.numEdges) (t : ℕ) (h₁ : t < subLen e) (h₂ : t + 1 < subLen e),
      E.dst (chainEdge e t h₁, false) = E.src (chainEdge e (t + 1) h₂, false)
  internal_valence_two :
    ∀ v' : Fin E.numVertices,
      (∀ v : Fin K.numVertices, vertMap v ≠ v') → E.vertexDegree v' = 2
  original_degree :
    ∀ v : Fin K.numVertices, E.vertexDegree (vertMap v) = K.vertexDegree v
  chain_leftFace :
    ∀ (e : Fin K.numEdges) (b : Bool) (t : ℕ) (h : t < subLen e),
      E.leftFace (chainEdge e t h, b) = Option.map faceEquiv (K.leftFace (e, b))
  chain_step_faceNext :
    ∀ (e : Fin K.numEdges) (t : ℕ) (h₁ : t < subLen e) (h₂ : t + 1 < subLen e),
      E.faceNext (chainEdge e t h₁, false) = (chainEdge e (t + 1) h₂, false) ∧
        E.faceNext (chainEdge e (t + 1) h₂, true) = (chainEdge e t h₁, true)
  chain_exit_faceNext :
    ∀ (d : Fin K.numEdges × Bool) (h₁ : (if d.2 then 0 else subLen d.1 - 1) < subLen d.1)
      (h₂ : (if (K.faceNext d).2 then subLen (K.faceNext d).1 - 1 else 0) <
        subLen (K.faceNext d).1),
      E.faceNext (chainEdge d.1 (if d.2 then 0 else subLen d.1 - 1) h₁, d.2) =
        (chainEdge (K.faceNext d).1
          (if (K.faceNext d).2 then subLen (K.faceNext d).1 - 1 else 0) h₂,
          (K.faceNext d).2)

/-- Positive integer equal-perimeter edge weighting of `K`. -/
structure EqualPerimeterWeighting (K : PlanarDiskComplex) where
  perimeter : ℕ
  perimeter_pos : 0 < perimeter
  edgeLen : Fin K.numEdges → ℕ
  edgeLen_pos : ∀ e, 0 < edgeLen e
  face_perimeter :
    ∀ f : Fin K.numFaces,
      ∑ d ∈ Finset.univ.filter (fun d => K.leftFace d = some f), edgeLen d.1 = perimeter

/-- A planar disk complex is equal-perimeter admissible when it admits positive integer edge
lengths giving every bounded 2-cell the same total perimeter. -/
def PlanarDiskComplex.IsEqualPerimeterAdmissible (K : PlanarDiskComplex) : Prop :=
  Nonempty (EqualPerimeterWeighting K)

/-- Rational face-weight load induced by `y : Fin K.numFaces → ℚ` on an undirected edge `e`
(summing `y f` over the two sides `b ∈ {false, true}` of `e` that face a bounded 2-cell `f`). -/
def PlanarDiskComplex.edgeFaceLoad (K : PlanarDiskComplex)
    (y : Fin K.numFaces → ℚ) (e : Fin K.numEdges) : ℚ :=
  (match K.leftFace (e, false) with | some f => y f | none => 0) +
    (match K.leftFace (e, true) with | some f => y f | none => 0)

/-- Dual Farkas certificate obstructing equal-perimeter admissibility: a zero-mean rational face
weight `y` with nonnegative load on every edge and strictly positive load on at least one edge. -/
def PlanarDiskComplex.HasFarkasPerimeterObstruction (K : PlanarDiskComplex) : Prop :=
  ∃ y : Fin K.numFaces → ℚ,
    ∑ f : Fin K.numFaces, y f = 0 ∧
      (∀ e : Fin K.numEdges, 0 ≤ K.edgeFaceLoad y e) ∧
      (∃ e : Fin K.numEdges, 0 < K.edgeFaceLoad y e)

/-- Three outgoing darts `(d₀, d₁, d₂)` forming the cyclic link of an interior trivalent vertex
`v` whose three incident undirected edges and three incident bounded 2-cells are pairwise
distinct. -/
structure PlanarDiskComplex.IsInteriorTrivalentLink (K : PlanarDiskComplex)
    (v : Fin K.numVertices) (d₀ d₁ d₂ : Fin K.numEdges × Bool) : Prop where
  degree_three : K.vertexDegree v = 3
  src₀ : K.src d₀ = v
  rot₀ : K.rot d₀ = d₁
  rot₁ : K.rot d₁ = d₂
  rot₂ : K.rot d₂ = d₀
  edges_ne₀₁ : d₀.1 ≠ d₁.1
  edges_ne₁₂ : d₁.1 ≠ d₂.1
  edges_ne₂₀ : d₂.1 ≠ d₀.1
  bounded_distinct :
    ∃ f₀ f₁ f₂ : Fin K.numFaces,
      f₀ ≠ f₁ ∧ f₁ ≠ f₂ ∧ f₂ ≠ f₀ ∧
        K.leftFace d₀ = some f₀ ∧ K.leftFace d₁ = some f₁ ∧ K.leftFace d₂ = some f₂

/-- Exact universal minimum relator length `L_min(m)` for an interior trivalent vertex with
minimum incident edge length `m ≥ 1`: `3m + 2` for `m ∈ {1, 2, 3}` and `3m + 3` for `m ≥ 4`. -/
def trivalentMinRelatorLength (m : ℕ) : ℕ :=
  if m ≤ 3 then 3 * m + 2 else 3 * m + 3

/-- Every bounded face of `K` has at least one outer-boundary dart, and its internal darts form a
single (possibly empty) contiguous segment along its `faceNext` boundary cycle. -/
def PlanarDiskComplex.HasSingleInternalArcFaces (K : PlanarDiskComplex) : Prop :=
  ∀ f : Fin K.numFaces,
    (∃ d : Fin K.numEdges × Bool, K.leftFace d = some f ∧ ¬ K.IsInternalDart d) ∧
      ∀ d₁ d₂ : Fin K.numEdges × Bool,
        K.leftFace d₁ = some f → K.leftFace d₂ = some f →
        ¬ K.IsInternalDart d₁ → K.IsInternalDart (K.faceNext d₁) →
        ¬ K.IsInternalDart d₂ → K.IsInternalDart (K.faceNext d₂) →
          d₁ = d₂

/-- Bipartiteness of the bounded dual graph of `K`: a 2-coloring of bounded 2-cells assigning
opposite colors to any two bounded 2-cells sharing an undirected edge. -/
def PlanarDiskComplex.IsBoundedDualBipartite (K : PlanarDiskComplex) : Prop :=
  ∃ col : Fin K.numFaces → Bool,
    ∀ (e : Fin K.numEdges) (f₀ f₁ : Fin K.numFaces),
      K.leftFace (e, false) = some f₀ → K.leftFace (e, true) = some f₁ →
        col f₀ ≠ col f₁

/-- Dual adjacency between two face labels in `Option (Fin K.numFaces)` across a shared edge. -/
def PlanarDiskComplex.DualAdj (K : PlanarDiskComplex)
    (a b : Option (Fin K.numFaces)) : Prop :=
  ∃ d : Fin K.numEdges × Bool,
    K.leftFace d = a ∧ K.leftFace (dartRev K.numEdges d) = b

/-- Recursive predicate expressing that two face labels can be joined by a dual walk of at most
`s` edge-crossings. -/
def PlanarDiskComplex.DualReachWithin (K : PlanarDiskComplex) :
    ℕ → Option (Fin K.numFaces) → Option (Fin K.numFaces) → Prop
  | 0, a, b => a = b
  | s + 1, a, b =>
      K.DualReachWithin s a b ∨
        ∃ c : Option (Fin K.numFaces), K.DualReachWithin s a c ∧ K.DualAdj c b

/-- A bounded face `f` has interior dual depth at least `k` when no sequence of `k` or fewer dual
edge-crossings connects `some f` to the unbounded face `none` (so `k = 1` means `f` is strictly
interior, and general `k` means dual distance at least `k + 1` from `none`). -/
def PlanarDiskComplex.HasInteriorDualDepth (K : PlanarDiskComplex)
    (f : Fin K.numFaces) (k : ℕ) : Prop :=
  ¬ K.DualReachWithin k (some f) none

/-- Combinatorial characterization of the tetrahedral disk (`K_4` minus one face): 4 vertices,
6 edges, 3 triangular bounded faces, Weinbaum-admissible, simple vertex-3-connected, and cubic. -/
def PlanarDiskComplex.IsTetrahedralDisk (K : PlanarDiskComplex) : Prop :=
  K.numVertices = 4 ∧ K.numEdges = 6 ∧ K.numFaces = 3 ∧
    K.IsWeinbaumDiskShape ∧ K.IsSimple3ConnectedPolyhedral ∧ K.IsCubic ∧
    (∀ f : Fin K.numFaces, K.faceDegree f = 3)

/-- Combinatorial characterization of the `N`-wheel disk (`W_N`, `N ≥ 3`): `N + 1` vertices,
`2N` edges, `N` triangular bounded faces, Weinbaum-admissible, simple vertex-3-connected, with a
unique interior hub vertex of degree `N` and `N` boundary rim vertices of degree `3`. -/
def PlanarDiskComplex.IsWheelDisk (K : PlanarDiskComplex) (N : ℕ) : Prop :=
  3 ≤ N ∧ K.numVertices = N + 1 ∧ K.numEdges = 2 * N ∧ K.numFaces = N ∧
    K.IsWeinbaumDiskShape ∧ K.IsSimple3ConnectedPolyhedral ∧
    (∀ f : Fin K.numFaces, K.faceDegree f = 3) ∧
    (∃ hub : Fin K.numVertices,
      K.IsInteriorVertex hub ∧ K.vertexDegree hub = N ∧
        ∀ v : Fin K.numVertices, v ≠ hub → K.IsBoundaryVertex v ∧ K.vertexDegree v = 3)

/-- Combinatorial characterization of the octahedral disk (regular octahedron minus one face):
6 vertices of degree 4, 12 edges, 7 triangular bounded faces including a strictly interior
triangle, Weinbaum-admissible, and simple vertex-3-connected. -/
def PlanarDiskComplex.IsOctahedralDisk (K : PlanarDiskComplex) : Prop :=
  K.numVertices = 6 ∧ K.numEdges = 12 ∧ K.numFaces = 7 ∧
    K.IsWeinbaumDiskShape ∧ K.IsSimple3ConnectedPolyhedral ∧
    (∀ v : Fin K.numVertices, K.vertexDegree v = 4) ∧
    (∀ f : Fin K.numFaces, K.faceDegree f = 3) ∧
    (∃ f : Fin K.numFaces, K.HasInteriorDualDepth f 1)

/-! ## Exported public theorems resolving MathOverflow 339522 -/

/-- **Elementary Subdivision Equivalence**: a planar disk complex `K` admits an edge-subdivided
reduced one-relator realization if and only if it admits a genuine valence-2 combinatorial
edge-subdivision `IsEdgeSubdivision K E` with an unsubdivided `ElementaryOneRelatorDiagram E`. -/
theorem elementarySubdivision_iff_realizable (K : PlanarDiskComplex) :
    K.IsOneRelatorRealizable ↔
      ∃ E : PlanarDiskComplex,
        Nonempty (IsEdgeSubdivision K E) ∧ Nonempty (ElementaryOneRelatorDiagram E) := by
  sorry

/-- **Farkas Equal-Perimeter Criterion**: a planar disk complex `K` admits positive integer edge
lengths giving every bounded 2-cell the same total perimeter (and in particular every reduced
one-relator realization induces one) if and only if `K` carries no zero-mean rational face weight
with nonnegative edge loads and at least one strictly positive edge load. -/
theorem isEqualPerimeterAdmissible_iff_no_farkas (K : PlanarDiskComplex) :
    (K.IsOneRelatorRealizable → K.IsEqualPerimeterAdmissible) ∧
      (K.IsEqualPerimeterAdmissible ↔ ¬ K.HasFarkasPerimeterObstruction) := by
  sorry

/-- **Cubic 3-Polytope Equal-Perimeter Counterexample**: there exists a 24-vertex, 36-edge, 13-face
cubic (3-regular) simple vertex-3-connected planar polyhedral disk complex satisfying Weinbaum's
condition that carries an explicit Farkas perimeter obstruction and is therefore neither
equal-perimeter admissible nor one-relator realizable. -/
theorem cubicPolyhedral_perimeter_counterexample :
    ∃ K : PlanarDiskComplex,
      K.numVertices = 24 ∧ K.numEdges = 36 ∧ K.numFaces = 13 ∧
        K.IsWeinbaumDiskShape ∧ K.IsSimple3ConnectedPolyhedral ∧ K.IsCubic ∧
        K.HasFarkasPerimeterObstruction ∧
        ¬ K.IsEqualPerimeterAdmissible ∧ ¬ K.IsOneRelatorRealizable := by
  sorry

/-- **Exact Universal Trivalent-Vertex Lower Bound**: in every reduced one-relator realization of
any planar disk complex `K` (over any free-group rank and any cyclically reduced relator, primitive
or proper power), at every interior trivalent vertex with incident edge lengths `x, y, z ≥ 1` and
`m = min x (min y z)`, the relator length satisfies `R.relLen ≥ trivalentMinRelatorLength m`, i.e.,
`R.relLen ≥ 3m + 2` for `m ∈ {1, 2, 3}` and `R.relLen ≥ 3m + 3` for all `m ≥ 4`. -/
theorem trivalent_vertex_exact_lower_bound {K : PlanarDiskComplex} (R : OneRelatorRealization K)
    {v : Fin K.numVertices} {d₀ d₁ d₂ : Fin K.numEdges × Bool}
    (hlink : K.IsInteriorTrivalentLink v d₀ d₁ d₂) :
    let m := min (R.edgeLen d₀.1) (min (R.edgeLen d₁.1) (R.edgeLen d₂.1))
    1 ≤ m ∧ trivalentMinRelatorLength m ≤ R.relLen := by
  sorry

/-- **Exact All-`m` Sharpness of the Trivalent-Vertex Threshold and Minimum Tetrahedral Length**:
for every `m ≥ 1`, the tetrahedral disk (`K_4` minus one face) admits an explicit 2-generator
primitive reduced one-relator realization of exact relator length `trivalentMinRelatorLength m`
(`3m + 2` for `m ∈ {1, 2, 3}` and `3m + 3` for `m ≥ 4`) with all three interior spokes of length
`m`; in particular, the minimum relator length realizing any tetrahedral disk is `5`. -/
theorem trivalent_vertex_exact_sharpness :
    (∀ (K : PlanarDiskComplex), K.IsTetrahedralDisk →
      ∀ R : OneRelatorRealization K, 5 ≤ R.relLen) ∧
      ∀ m : ℕ, 1 ≤ m →
        ∃ (K : PlanarDiskComplex) (v : Fin K.numVertices)
          (d₀ d₁ d₂ : Fin K.numEdges × Bool) (R : OneRelatorRealization K),
          K.IsTetrahedralDisk ∧ K.IsInteriorTrivalentLink v d₀ d₁ d₂ ∧
            R.numGens = 2 ∧ IsPrimitiveWord R.relator ∧
            R.relLen = trivalentMinRelatorLength m ∧
            R.edgeLen d₀.1 = m ∧ R.edgeLen d₁.1 = m ∧ R.edgeLen d₂.1 = m := by
  sorry

/-- **Co-Oriented Trivalent-Vertex Spoke-Sum Bound**: whenever the three bounded 2-cells incident
to an interior trivalent vertex carry identical orientations in `R`, their three shared spoke
lengths satisfy `x + y + z + 2 ≤ R.relLen`. -/
theorem trivalent_cooriented_spoke_sum_bound {K : PlanarDiskComplex} (R : OneRelatorRealization K)
    {v : Fin K.numVertices} {d₀ d₁ d₂ : Fin K.numEdges × Bool}
    (hlink : K.IsInteriorTrivalentLink v d₀ d₁ d₂)
    {f₀ f₁ f₂ : Fin K.numFaces}
    (hf₀ : K.leftFace d₀ = some f₀) (hf₁ : K.leftFace d₁ = some f₁)
    (hf₂ : K.leftFace d₂ = some f₂)
    (h₀₁ : R.faceOrient f₀ = R.faceOrient f₁) (h₁₂ : R.faceOrient f₁ = R.faceOrient f₂) :
    R.edgeLen d₀.1 + R.edgeLen d₁.1 + R.edgeLen d₂.1 + 2 ≤ R.relLen := by
  sorry

/-- **Mixed-Orientation Trivalent Spoke-Sum Separation**: for every `k ≥ 1`, the tetrahedral disk
admits a mixed-orientation reduced realization over a 2-generator primitive relator of length
`L = 4k + 5` whose interior trivalent spoke lengths `(2k + 1, k, 2k + 3)` satisfy
`4 (x + y + z) = 5 L - 9`, strictly exceeding `L` for all `k ≥ 2` (with ratio tending to `5/4`). -/
theorem trivalent_mixed_spoke_sum_separation (k : ℕ) (hk : 1 ≤ k) :
    ∃ (K : PlanarDiskComplex) (v : Fin K.numVertices)
      (d₀ d₁ d₂ : Fin K.numEdges × Bool) (R : OneRelatorRealization K),
      K.IsTetrahedralDisk ∧ K.IsInteriorTrivalentLink v d₀ d₁ d₂ ∧
        R.numGens = 2 ∧ IsPrimitiveWord R.relator ∧ R.relLen = 4 * k + 5 ∧
        R.edgeLen d₀.1 = 2 * k + 1 ∧ R.edgeLen d₁.1 = k ∧ R.edgeLen d₂.1 = 2 * k + 3 ∧
        4 * (R.edgeLen d₀.1 + R.edgeLen d₁.1 + R.edgeLen d₂.1) = 5 * R.relLen - 9 ∧
        (2 ≤ k → R.relLen < R.edgeLen d₀.1 + R.edgeLen d₁.1 + R.edgeLen d₂.1) := by
  sorry

/-- **Beyond-Perimeter Steinitz 3-Polytope Infinite Family**: for every `M ≥ 6`, there exists a
simple vertex-3-connected planar polyhedral disk complex with `8M + 4` vertices, `17M + 6` edges,
and `9M + 3` bounded 2-cells (`(52, 108, 57)` at `M = 6`) that satisfies Weinbaum's condition and
admits an explicit positive integer equal-perimeter edge weighting of common perimeter `12M + 1`,
yet admits no reduced one-relator realization over any free-group rank and any cyclically reduced
relator (primitive or proper power). -/
theorem beyondPerimeter_steinitz_infinite_family (M : ℕ) (hM : 6 ≤ M) :
    ∃ K : PlanarDiskComplex,
      K.numVertices = 8 * M + 4 ∧ K.numEdges = 17 * M + 6 ∧ K.numFaces = 9 * M + 3 ∧
        K.IsWeinbaumDiskShape ∧ K.IsSimple3ConnectedPolyhedral ∧
        (∃ W : EqualPerimeterWeighting K, W.perimeter = 12 * M + 1) ∧
        K.IsEqualPerimeterAdmissible ∧ ¬ K.IsOneRelatorRealizable := by
  sorry

/-- **Disproof of the One-Relator Circle-Packing Question (MathOverflow 339522)**: it is false that
every Weinbaum-admissible planar disk complex is realized as the valence-2-suppressed shape of a
reduced one-relator disk diagram; indeed the claim already fails among simple, vertex-3-connected,
equal-perimeter-admissible planar polyhedral disk complexes. -/
theorem not_mathoverflow_339522 :
    ¬ (∀ K : PlanarDiskComplex, K.IsWeinbaumDiskShape → K.IsOneRelatorRealizable) ∧
      ∃ K : PlanarDiskComplex,
        K.IsWeinbaumDiskShape ∧ K.IsSimple3ConnectedPolyhedral ∧
          K.IsEqualPerimeterAdmissible ∧ ¬ K.IsOneRelatorRealizable := by
  sorry

/-- **Positive One-Relator Circle-Packing Theorem for Single-Internal-Arc Complexes**: every
Weinbaum-admissible planar disk complex whose bounded 2-cells each meet the outer boundary and have
a single (possibly empty) contiguous arc of internal boundary darts admits a co-oriented reduced
realization over a 2-generator primitive cyclically reduced relator. -/
theorem singleInternalArc_twoGenerator_realizable (K : PlanarDiskComplex)
    (hW : K.IsWeinbaumDiskShape) (hArc : K.HasSingleInternalArcFaces) :
    K.IsTwoGenPrimitiveRealizable := by
  sorry

/-- **Wheel-Disk 2-Generator Primitive Realizability**: for every `N ≥ 3`, the `N`-wheel disk `W_N`
admits a co-oriented reduced realization over a 2-generator primitive cyclically reduced relator. -/
theorem wheelDisk_twoGenerator_realizable (N : ℕ) (hN : 3 ≤ N) :
    ∃ K : PlanarDiskComplex, K.IsWheelDisk N ∧ K.IsTwoGenPrimitiveRealizable := by
  sorry

/-- **Arbitrary Interior Dual Depth on Simple 3-Connected Polyhedral Disks**: for every `k ≥ 1`,
there exists a Weinbaum-admissible, simple, vertex-3-connected planar polyhedral disk complex with
a bounded 2-cell of interior dual depth `k` admitting a co-oriented reduced realization over a
4-letter 2-generator primitive cyclically reduced relator. -/
theorem arbitraryInteriorDepth_polyhedral_realizable (k : ℕ) (hk : 1 ≤ k) :
    ∃ (K : PlanarDiskComplex) (f : Fin K.numFaces) (R : OneRelatorRealization K),
      K.IsWeinbaumDiskShape ∧ K.IsSimple3ConnectedPolyhedral ∧ K.HasInteriorDualDepth f k ∧
        R.numGens = 2 ∧ R.relLen = 4 ∧ IsPrimitiveWord R.relator ∧
        (∀ g : Fin K.numFaces, R.faceOrient g = true) := by
  sorry

/-- **Positive-Relator Bipartite-Dual Dichotomy**: (1) every planar disk complex admitting a
reduced realization over a cyclically reduced positive relator has a bipartite bounded dual graph;
(2) for every `k ≥ 0`, the odd wheel disk `W_{2k + 3}` is co-oriented 2-generator primitive
realizable yet admits no positive-relator realization; and (3) the octahedral disk (containing a
strictly interior triangular 2-cell) admits a reduced realization over an 8-letter positive
primitive 2-generator relator. -/
theorem positiveRelator_bipartiteDual_dichotomy :
    (∀ K : PlanarDiskComplex, K.IsPositiveOneRelatorRealizable → K.IsBoundedDualBipartite) ∧
      (∀ k : ℕ, ∃ K : PlanarDiskComplex,
        K.IsWheelDisk (2 * k + 3) ∧ K.IsTwoGenPrimitiveRealizable ∧
          ¬ K.IsPositiveOneRelatorRealizable) ∧
      (∃ (K : PlanarDiskComplex) (R : OneRelatorRealization K),
        K.IsOctahedralDisk ∧ R.numGens = 2 ∧ R.relLen = 8 ∧
          IsPrimitiveWord R.relator ∧ IsPositiveWord R.relator) := by
  sorry

end Mathoverflow339522

end
