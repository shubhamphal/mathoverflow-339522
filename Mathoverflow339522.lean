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

section Helpers

private abbrev FL:=FreeLiteral
private abbrev ZM:=ZMod
private abbrev A2:=@Nat.zero_le
private abbrev A3:=@Nat.mod_self
private abbrev A4:=@List.getElem_append_left
private abbrev A5:=@List.getElem_append_right
private abbrev A8:=@Bool.not_true
private abbrev A9:=@Bool.not_false
private abbrev Ab:=@Function.Injective
private abbrev Ae:=@Equiv.symm_apply_apply
private abbrev Af:=@Equiv.apply_symm_apply
private abbrev Ah:=PlanarDiskComplex
private abbrev Ai:=OneRelatorRealization
private abbrev Aj:=EqualPerimeterWeighting
private abbrev Am:=@Relation.ReflTransGen
private abbrev An:=@Nat.mod_lt
private abbrev Ao:=@Nat.mod_eq_of_lt
private abbrev Ap:=@Nat.add_mod_right
private abbrev cA:=@congrArg
private abbrev Aq:=@Bool.false_ne_true
private abbrev Au:=@Option.some.inj
private abbrev Aw:=@Fin.ext_iff
private abbrev Ax:=@Finset.mem_filter
private abbrev Ay:=@Finset.mem_univ
private abbrev Az:=@List.getElem_cons_zero
private abbrev B0:=@List.getElem_cons_succ
private abbrev B1:=@List.getElem_ofFn
private abbrev B2:=@List.length_cons
private abbrev B3:=@List.length_nil
private abbrev B4:=@List.length_ofFn
private abbrev B5:=@List.length_map
private abbrev Bc:=@Finset.card_image_of_injective
private abbrev Bd:=@Finset.mem_singleton
private abbrev Be:=@Finset.mem_insert
private abbrev Bf:=@Finset.sum_congr
private noncomputable abbrev Bh:=@Fintype.equivFin
private abbrev Bi:=@ZMod.val_natCast_of_lt
private abbrev Bk:=@ZMod.natCast_zmod_val
private abbrev Bm:=@Nat.sub_add_cancel
private abbrev Bn:=@Nat.zero_ne_one
private abbrev Bo:=@Nat.one_ne_zero
private abbrev Bq:=@Nat.add_mul_div_right
private abbrev Br:=@Nat.add_mul_mod_self_right
private abbrev Bs:=@Nat.div_eq_of_lt
private abbrev Bt:=@Nat.lt_of_lt_of_le
private abbrev Bu:=@Nat.le_of_lt
private abbrev Bv:=@Nat.ne_of_gt
private abbrev fx:=@Fin.ext
private abbrev px:=@Prod.ext
private abbrev sr:=@Sum.inr
private abbrev ep:=Equiv.Perm
private abbrev Bw:=@Nat.succ_pos
private abbrev Bx:=@Nat.add_comm
private abbrev By:=@Nat.mul_comm
private abbrev Bz:=@Nat.div_add_mod
private abbrev C0:=@Nat.le_add_left
private abbrev C1:=@List.mem_cons
private abbrev C2:=@List.not_mem_nil
private abbrev C4:=@List.map_map
private abbrev C9:=@Fin.val_zero
private abbrev Ca:=@Fin.val_one
private abbrev Cc:=@Nat.add_mod
private abbrev Cf:=@Nat.sub_lt
private abbrev Ch:=@Nat.ne_of_lt
private abbrev Cr:=@List.sum_cons
private abbrev Cv:=@Finset.card_insert_of_notMem
private abbrev Cy:=@Fintype.card_prod
private abbrev Cz:=@Fintype.card_fin
private abbrev D4:=@Relation.ReflTransGen.tail
private abbrev D5:=@Relation.ReflTransGen.refl
private abbrev D6:=@Relation.ReflTransGen.single
private abbrev D7:=@Relation.ReflTransGen.trans
private noncomputable abbrev D9:=@Classical.choose
private abbrev De:=@Eq.trans
private abbrev Fn:=Fin
private abbrev Ls:=List
private abbrev Op:=Option
private abbrev Fs:=Finset
private abbrev Dv:=@Nat.succ_le_of_lt
private abbrev E3:=@List.getElem_map
private abbrev E6:=@List.nodup_iff_injective_get
private abbrev E8:=@Fin.castSucc
private abbrev Ea:=@if_neg
private abbrev Eb:=@if_pos
private abbrev Ec:=@dif_neg
private abbrev Ed:=@dif_pos
private abbrev Ee:=@add_assoc
private abbrev Ef:=@sub_eq_add_neg
private abbrev Eh:=@Nat.cast_add
private abbrev Ei:=@Nat.lt_of_le_of_lt
private abbrev Ej:=@Nat.le_refl
private abbrev El:=@Or.inl
private abbrev Em:=@Or.inr
private abbrev En:=@Finset.sum_add_distrib
private abbrev Eo:=@Nat.mod_add_mod
private noncomputable abbrev Ep:=@Classical.choose_spec
private abbrev Er:=@Nat.one_pos
private abbrev Ev:=@List.length_append
private abbrev Ew:=@List.length_singleton
private abbrev Ex:=@add_zero
private abbrev Ey:=@zero_add
private abbrev Ez:=@absurd
private abbrev H0:=@zpow_natCast
private lemma jd {n : ℕ} (f : Fn (n + 1) → ℚ) :
 (∑ i:Fn (n+1),f i)=(∑ j:Fn n,f j.castSucc)+f (Fin.last n):=by
 have Qm:Fin.last n∉Finset.univ.image (E8:Fn n->Fn (n+1)):=by
  simp only[Finset.mem_image,Ay,true_and];rintro⟨j,hj⟩;exact Ch j.2 (cA Fin.val hj)
 have l:(Finset.univ:Fs (Fn (n+1)))=insert (Fin.last n) (Finset.univ.image (E8:Fn n->Fn (n+1))):=by
  ext i;simp only[Ay,Be,Finset.mem_image,true_and,true_iff]
  exact Fin.lastCases (El rfl) (fun j=>Em ⟨j,rfl⟩) i
 rw[l,Finset.sum_insert Qm,Finset.sum_image (fun a _ b _ h=>Fin.castSucc_inj.mp h),add_comm]
private lemma JN {ι : Type} (s : Fs ι) (f : ι → ℚ) (a : ℚ) : (∑ i∈s,f i)*a=∑ i∈s,f i*a:=by
 induction s using Finset.cons_induction with
 | empty=>simp
 | cons x t hx ih=>rw[Finset.sum_cons,Finset.sum_cons,add_mul,ih]
private lemma yT {ι : Type} (s : Fs ι) (a : ℚ) (f : ι → ℚ) : a*(∑ i∈s,f i)=∑ i∈s,a*f i:=by
 induction s using Finset.cons_induction with
 | empty=>simp
 | cons x t hx ih=>rw[Finset.sum_cons,Finset.sum_cons,mul_add,ih]
private lemma y7 {ι : Type} (s : Fs ι) (f : ι → ℕ) : ((∑ i∈s,f i:ℕ):ℚ)=∑ i∈s,(f i:ℚ):=by
 induction s using Finset.cons_induction with
 | empty=>simp
 | cons x t hx ih=>rw[Finset.sum_cons,Finset.sum_cons,Eh,ih]
private lemma X1 {ι : Type} (s : Fs ι) (f : ι → ℚ) (a : ℚ) : (∑ i∈s,f i)/a=∑ i∈s,f i/a:=by
 simp only[div_eq_mul_inv,JN]
private lemma ja {p a b c : ℕ} (hp : 0 < p) (h : (a + c) % p = (b + c) % p) :a%p=b%p:=by
 have ha:a%p<p:=An a hp;have hb:b%p<p:=An b hp;have hc:c%p<p:=An c hp
 have h1:(a%p+c%p)%p=(b%p+c%p)%p:=by rwa[←Cc,←Cc]
 have JG:∀ x:ℕ,x<2*p->x%p=if x<p then x else x-p:=by
  intro x hx
  split_ifs with jW
  · exact Ao jW
  · have l:x-p<p:=by omega
    conv_lhs=>rw[show x=(x-p)+p by omega]
    rw[Ap,Ao l]
 rw[JG (a%p+c%p) (by omega),JG (b%p+c%p) (by omega)] at h1
 split_ifs at h1<;>omega
private lemma yh {r : ℕ} (s : Fs (Fn r)) (g : {i : Fn r // i ∈ s} → ℚ) (h : Fn r → ℚ) :
 (∑ i:Fn r,(if hi:i∈s then g ⟨i,hi⟩ else 0)*h i)=∑ x:{i:Fn r//i∈s},g x*h x.1:=by
 let F:Fn r->ℚ:=fun i=>if hi:i∈s then g ⟨i,hi⟩*h i else 0
 calc
  (∑ i:Fn r,(if hi:i∈s then g ⟨i,hi⟩ else 0)*h i)
   = ∑ i:Fn r,F i:=Bf rfl fun i _=>by
    dsimp only[F];split_ifs<;>simp
  _ = ∑ i∈s,F i:=by
   symm
   refine Finset.sum_subset (Finset.subset_univ s) fun i _ hi=> ?_;simp[F,hi]
  _ = ∑ x∈s.attach,F x.1:=(Finset.sum_attach s F).symm
  _ = ∑ x∈s.attach,g x*h x.1:=Bf rfl fun x _=>Ed x.2
  _ = ∑ x:{i:Fn r//i∈s},g x*h x.1:=rfl
private lemma X2 :∀(n:ℕ) {r:ℕ} (A:Fn r->Fn n->ℚ) (b:Fn r->ℚ), (∃ y:Fn n->ℚ,∀ i,b i≤∑ j,A i j*y j)∨
 (∃ w:Fn r->ℚ,(∀ i,0≤w i)∧(∀ j,∑ i,w i*A i j=0)∧0<∑ i,w i*b i)
 | 0,r,_,b=>by
  by_cases h:∀ i,b i≤0
  · exact El ⟨Fin.elim0,fun i=>by simpa using h i⟩
  · have ⟨Jx,XJ⟩:∃ i,0<b i:=by
     by_contra h';exact h fun i=>le_of_not_gt fun hi=>h' ⟨i,hi⟩
    refine Em ⟨fun i=>if i=Jx then 1 else 0,
     fun i=>by dsimp only;split_ifs;exacts [zero_le_one,le_rfl],
     fun j=>Fin.elim0 j,by simpa[ite_mul] using XJ⟩
 | n+1,r,A,b=>by
  let l:Fn (n+1):=Fin.last n;let P:=Finset.univ.filter fun i:Fn r=>0<A i l
  let N:=Finset.univ.filter fun i:Fn r=>A i l<0;let Z:=Finset.univ.filter fun i:Fn r=>A i l=0
  let I:Type:={i//i∈Z}⊕({i//i∈P}×{k//k∈N});let e:Fn (Fintype.card I)≃I:=(Bh I).symm
  let B:I->Fn n->ℚ
   | Sum.inl z,j=>A z.1 j.castSucc
   | Sum.inr (p,q),j=>A p.1 l*A q.1 j.castSucc-A q.1 l*A p.1 j.castSucc
  let d:I->ℚ
   | Sum.inl z=>b z.1| Sum.inr (p,q)=>A p.1 l*b q.1-A q.1 l*b p.1
  have hP:∀ p:{i//i∈P},0<A p.1 l:=fun p=>(Finset.mem_filter.mp p.2).2
  have hN:∀ q:{i//i∈N},0< -A q.1 l:=fun q=>neg_pos.mpr (Finset.mem_filter.mp q.2).2
  have hZ:∀ z:{i//i∈Z},A z.1 l=0:=fun z=>(Finset.mem_filter.mp z.2).2
  rcases X2 n (fun t j=>B (e t) j) (fun t=>d (e t)) with⟨y',hy'⟩|⟨u,T,S,Y⟩
  · let f:Fn r->ℚ:=fun i=>∑ j:Fn n,A i (E8 j)*y' j;let lo:Fn r->ℚ:=fun p=>(b p-f p)/A p l
    let hi:Fn r->ℚ:=fun q=>(f q-b q)/(-A q l)
    have Q:∀ p∈P,∀ q∈N,lo p≤hi q:=fun p hp q hq=>by
     have h1:=hy' (e.symm (Sum.inr (⟨p,hp⟩,⟨q,hq⟩)))
     simp only[Equiv.apply_symm_apply,B,d,sub_mul,Finset.sum_sub_distrib,mul_assoc,←yT] at h1
     change A p l*b q-A q l*b p≤A p l*f q-A q l*f p at h1
     rw[div_le_div_iff₀ (hP ⟨p,hp⟩) (hN ⟨q,hq⟩)]
     have h2:(f q-b q)*A p l-(b p-f p)* -A q l=(A p l*f q-A q l*f p)-(A p l*b q-A q l*b p):=by
      rw[sub_mul,sub_mul,mul_neg,mul_neg,
       mul_comm (f q),mul_comm (b q),mul_comm (b p),mul_comm (f p)]
      simp only[Ef,neg_add_rev,neg_neg,add_assoc,add_left_comm,add_comm]
     exact sub_nonneg.mp (h2.symm▸sub_nonneg.mpr h1)
    let t:ℚ:=if hPn:P.Nonempty then P.sup' hPn lo else if hNn:N.Nonempty then N.inf' hNn hi else 0
    refine El ⟨Fin.lastCases t fun j=>y' j,fun i=> ?_⟩
    rw[jd];simp only[Fin.lastCases_castSucc,Fin.lastCases_last];change b i≤f i+A i l*t
    rcases lt_trichotomy (A i l) 0 with hn|hz|hp
    · have C:i∈N:=Finset.mem_filter.mpr ⟨Ay i,hn⟩
      have O:t≤hi i:=by
       dsimp only[t];split_ifs with hPn hNn
       · exact Finset.sup'_le hPn lo fun p hp=>Q p hp i C
       · exact Finset.inf'_le hi C
       · exact False.elim (hNn ⟨i,C⟩)
      have h2:=(le_div_iff₀ (neg_pos.mpr hn)).mp O
      have:b i+t* -A i l≤f i:=by
       simpa[sub_eq_add_neg,add_comm,add_left_comm] using add_le_add_right h2 (b i)
      simpa[mul_neg,mul_comm] using le_sub_iff_add_le.mpr this
    · simpa[B,d,f,hz] using hy' (e.symm (Sum.inl ⟨i,Finset.mem_filter.mpr ⟨Ay i,hz⟩⟩))
    · have X:i∈P:=Finset.mem_filter.mpr ⟨Ay i,hp⟩
      have O:lo i≤t:=by dsimp only[t];rw[Ed ⟨i,X⟩];exact Finset.le_sup' lo X
      simpa[mul_comm,add_comm] using sub_le_iff_le_add.mp ((div_le_iff₀ hp).mp O)
  · let v:I->ℚ:=fun s=>u (e.symm s);have J:∀ s,0≤v s:=fun s=>T _
    let w:Fn r->ℚ:=fun i=>(if h:i∈Z then v (Sum.inl ⟨i,h⟩) else 0)+
     (if h:i∈P then ∑ q:{k//k∈N},(-A q.1 l)*v (Sum.inr (⟨i,h⟩,q)) else 0)+
     (if h:i∈N then ∑ p:{k//k∈P},A p.1 l*v (Sum.inr (p,⟨i,h⟩)) else 0)
    have G:∀ c:Fn r->ℚ,∑ i,w i*c i=(∑ z:{k//k∈Z},v (Sum.inl z)*c z.1)+
     ∑ p:{k//k∈P},∑ q:{k//k∈N},v (Sum.inr (p,q))*(A p.1 l*c q.1-A q.1 l*c p.1):=
     fun c=>by
      dsimp only[w];simp only[add_mul,En]
      rw[yh Z (fun z=>v (Sum.inl z)) c,yh P (fun p=>∑ q,(-A q.1 l)*v (Sum.inr (p,q))) c,
       yh N (fun q=>∑ p,A p.1 l*v (Sum.inr (p,q))) c,Ee]
      congr 1;simp only[JN];rw[Finset.sum_comm (f:=fun q p=>A p.1 l*v (Sum.inr (p,q))*c q.1),←En]
      refine Bf rfl fun p _=> ?_;rw[←En];refine Bf rfl fun q _=> ?_
      rw[mul_sub,neg_mul,Ef,add_comm];congr 1
      · rw[mul_comm (A p.1 l),mul_assoc]
      · rw[neg_mul,mul_comm (A q.1 l),mul_assoc]
    have U:∀ g:I->ℚ,((∑ z,v (Sum.inl z)*g (Sum.inl z))+
     ∑ p,∑ q,v (Sum.inr (p,q))*g (Sum.inr (p,q)))=∑ t,u t*g (e t):=fun g=>by
     have hp:(∑ p:{k//k∈P},∑ q:{k//k∈N},v (Sum.inr (p,q))*g (Sum.inr (p,q)))=
      ∑ o:{k//k∈P}×{k//k∈N},v (Sum.inr o)*g (Sum.inr o):=
      (Fintype.sum_prod_type (fun o=>v (Sum.inr o)*g (Sum.inr o))).symm
     rw[hp,←Fintype.sum_sum_type (fun s:I=>v s*g s),←e.sum_comp (fun s=>v s*g s)]
     exact Bf rfl fun t _=>by dsimp only[v];rw[Ae]
    refine Em ⟨w,fun i=>add_nonneg (add_nonneg (by split_ifs;exacts [J _,le_rfl])
     (by split_ifs;exacts [Finset.sum_nonneg fun q _=>mul_nonneg (le_of_lt (hN q)) (J _),le_rfl]))
     (by split_ifs;exacts [Finset.sum_nonneg fun p _=>mul_nonneg (le_of_lt (hP p)) (J _),le_rfl]),
     fun col=>Fin.lastCases (motive:=fun c=>∑ i,w i*A i c=0) ?_ (fun H=> ?_) col,?_⟩
    · refine(G fun i=>A i l).trans ?_
      have h1:(∑ z:{k//k∈Z},v (Sum.inl z)*A z.1 l)=0:=
       Finset.sum_eq_zero fun z _=>by rw[hZ z,mul_zero]
      have h2:(∑ p:{k//k∈P},∑ q:{k//k∈N},v (Sum.inr (p,q))*(A p.1 l*A q.1 l-A q.1 l*A p.1 l))=0:=
       Finset.sum_eq_zero fun p _=>Finset.sum_eq_zero fun q _=>by
        rw[mul_comm (A q.1 l),sub_self,mul_zero]
      rw[h1,h2,Ex]
    · exact(G fun i=>A i (E8 H)).trans ((U fun s=>B s H).trans (S H))
    · rwa[G b,U d]
private lemma Jm :∀(n r:ℕ) (A:Fn r->Fn n->ℚ) (c:Fn n->ℚ),
 (∃ y:Fn n->ℚ,(∀ i,0≤∑ j,A i j*y j)∧0<∑ j,c j*y j)∨
 (∃ w:Fn r->ℚ,(∀ i,0≤w i)∧∀ j,∑ i,w i*A i j+c j=0):=fun n r A c=>by
 rcases X2 n (Fin.lastCases c A) (Fin.lastCases 1 0) with⟨y,hy⟩|⟨w,o,l,hwb⟩
 · exact El ⟨y,fun i=>by simpa using hy (E8 i),
    lt_of_lt_of_le zero_lt_one (by simpa using hy (Fin.last r))⟩
 · rw[jd] at hwb;have q:0<w (Fin.last r):=by simpa using hwb
   refine Em ⟨fun i=>w (E8 i)/w (Fin.last r),fun i=>div_nonneg (o _) (le_of_lt q),fun j=> ?_⟩
   have h0:=cA (· /w (Fin.last r)) (l j);rw[jd,add_div,zero_div,X1] at h0
   simp only[Fin.lastCases_castSucc,Fin.lastCases_last,mul_div_cancel_left₀ _ (ne_of_gt q),
    mul_div_right_comm] at h0
   exact h0
private lemma y6 (m p : ℕ) (M : Fn m → Fn p → ℚ) :
 (∃ x:Fn p->ℚ,(∀ j:Fn p,0<x j)∧∀ i:Fn m,∑ j:Fn p,M i j*x j=0)∨(∃ y:Fn m->ℚ,
   (∀ j:Fn p,0≤∑ i:Fn m,y i*M i j)∧
   (∃ j:Fn p,0<∑ i:Fn m,y i*M i j)):=by
 by_cases l :
  ∃ k:Fn p,∃ y:Fn m->ℚ,(∀ j:Fn p,0≤∑ i:Fn m,M i j*y i)∧0<∑ i:Fn m,M i k*y i
 · right
   rcases l with⟨k,y,hy_nn,V6⟩
   refine⟨y,fun j=> ?_,⟨k,?_⟩⟩
   · simpa[mul_comm] using hy_nn j
   · simpa[mul_comm] using V6
 · left
   have o:∀ k:Fn p,∃ w:Fn p->ℚ,(∀ j:Fn p,0≤w j)∧∀ i:Fn m,∑ j:Fn p,w j*M i j+M i k=0:=by
    intro k;rcases Jm m p (fun j i=>M i j) (fun i=>M i k) with hy|hw
    · exact False.elim (l ⟨k,hy⟩)
    · exact hw
   choose wf hwf_nn hwf_eq using o
   let xk:Fn p->Fn p->ℚ:=fun k j=>wf k j+if j=k then 1 else 0
   refine⟨fun j=>∑ k:Fn p,xk k j,fun j=> ?_,fun i=> ?_⟩
   · refine Finset.sum_pos'
      (fun k _=>by
       dsimp only[xk]
       split_ifs
       · exact add_nonneg (hwf_nn k j) zero_le_one
       · exact add_nonneg (hwf_nn k j) le_rfl)
      ⟨j,Ay j,?_⟩
     dsimp only[xk];simp only[↓reduceIte];exact add_pos_of_nonneg_of_pos (hwf_nn j j) one_pos
   · simp only[yT];rw[Finset.sum_comm];refine Finset.sum_eq_zero fun k _=> ?_;have h0:=hwf_eq k i
     have h1:∑ j:Fn p,M i j*xk k j=∑ j:Fn p,wf k j*M i j+M i k:=by
      simp[xk,mul_add,Finset.sum_add_distrib,mul_comm]
     rw[h1,h0]
private lemma jq (K : Ah) (y : Fn K.numFaces → ℚ) (x : Fn K.numEdges → ℚ) : (∑ f:Fn K.numFaces,
  y f*∑ d∈Finset.univ.filter (fun d=>K.leftFace d=some f),x d.1)=
  ∑ e:Fn K.numEdges,K.edgeFaceLoad y e*x e:=by
 have l :
  ∀ d:Fn K.numEdges×Bool,(∑ f:Fn K.numFaces,if K.leftFace d=some f then y f*x d.1 else 0)=
    (match K.leftFace d with|some f=>y f|none=>0)*x d.1:=by
  intro d
  cases hd:K.leftFace d with
  | none=>simp
  | some f₀=>
   have:(∑ f:Fn K.numFaces,if some f₀=some f then y f*x d.1 else 0)=y f₀*x d.1:=by
    simp[Option.some.injEq]
   exact this
 calc
  (∑ f:Fn K.numFaces,y f*∑ d∈Finset.univ.filter (fun d=>K.leftFace d=some f),x d.1)
   = ∑ f:Fn K.numFaces,∑ d:Fn K.numEdges×Bool,if K.leftFace d=some f then y f*x d.1 else 0:=by
    refine Bf rfl fun f _=> ?_;rw[yT,Finset.sum_filter]
  _ = ∑ d:Fn K.numEdges×Bool,∑ f:Fn K.numFaces,if K.leftFace d=some f then y f*x d.1 else 0:=
   Finset.sum_comm
  _ = ∑ d:Fn K.numEdges×Bool,(match K.leftFace d with|some f=>y f|none=>0)*x d.1:=
   Bf rfl fun d _=>l d
  _ = ∑ e:Fn K.numEdges,K.edgeFaceLoad y e*x e:=by
   rw[Fintype.sum_prod_type];refine Bf rfl fun e _=> ?_;rw[Fintype.sum_bool,add_comm]
   dsimp only[PlanarDiskComplex.edgeFaceLoad];rw[add_mul];rfl
private lemma JO {p : ℕ} (x : Fn p → ℚ) (hx : ∀ j : Fn p, 0 < x j) : ∃(D:ℕ) (a:Fn p->ℕ),
  0<D∧(∀ j:Fn p,0<a j)∧∀ j:Fn p,(D:ℚ)*x j=(a j:ℚ):=by
 let D:ℕ:= ∏ j:Fn p,(x j).den
 have hD:0<D:=by
  have B:∀ s:Fs (Fn p),0< ∏ j∈s,(x j).den:=fun s=>Finset.cons_induction (by simp) (fun j t hj ih=>by
     rw[Finset.prod_cons];exact Nat.mul_pos (x j).den_pos ih) s
  exact B Finset.univ
 have Q8:∀ j:Fn p,∃ a:ℕ,0<a∧(D:ℚ)*x j=(a:ℚ):=by
  intro j;have r:(x j).den ∣ D:=Finset.dvd_prod_of_mem (fun k=>(x k).den) (Ay j)
  rcases r with⟨q,hq⟩
  have C:0<q:=by
   by_contra hq0
   have:q=0:=Nat.eq_zero_of_not_pos hq0
   rw[this,mul_zero] at hq;exact Bv hD hq
  have o:0<(x j).num:=Rat.num_pos.mpr (hx j);let a:ℕ:=(x j).num.natAbs*q
  have Ya:0<a:=Nat.mul_pos (Int.natAbs_pos.mpr (ne_of_gt o)) C;refine⟨a,Ya,?_⟩
  have l:((x j).den:ℚ)*x j=((x j).num:ℚ):=by rw[mul_comm,Rat.mul_den_eq_num]
  have G:((x j).num:ℚ)=((x j).num.natAbs:ℚ):=by
   have JJ:((x j).num.natAbs:ℤ)=(x j).num:=Int.natAbs_of_nonneg (le_of_lt o)
   simpa using (cA (Int.cast (R:=ℚ)) JJ).symm
  calc
   (D:ℚ)*x j=(q:ℚ)*(((x j).den:ℚ)*x j):=by
    rw[hq,Nat.cast_mul,mul_comm ((x j).den:ℚ) (q:ℚ),mul_assoc]
   _ = (q:ℚ)*((x j).num.natAbs:ℚ):=by rw[l,G]
   _ = (a:ℚ):=by simp[a,mul_comm]
 choose a Ya ha_eq using Q8
 exact⟨D,a,hD,Ya,ha_eq⟩
private lemma equalPerimeter_iff_no_farkas_proof (K : Ah) :
 K.IsEqualPerimeterAdmissible↔¬K.HasFarkasPerimeterObstruction:=by
 constructor
 · rintro⟨W⟩ ⟨y,q,hy_nn,⟨jy,Y5⟩⟩
   have KL :
    (∑ f:Fn K.numFaces,y f*∑ d∈Finset.univ.filter (fun d=>K.leftFace d=some f),
      (W.edgeLen d.1:ℚ))=0:=by
    have Qj:∀ f:Fn K.numFaces,
     (∑ d∈Finset.univ.filter (fun d=>K.leftFace d=some f),(W.edgeLen d.1:ℚ))=
      (W.perimeter:ℚ):=fun f=>by
     rw[←y7 _ _,W.face_perimeter f]
    simp only[Qj,←JN,q,zero_mul]
   rw[jq K y (fun e=>(W.edgeLen e:ℚ))] at KL
   have G:0<∑ e:Fn K.numEdges,K.edgeFaceLoad y e*(W.edgeLen e:ℚ):=Finset.sum_pos'
     (fun e _=>mul_nonneg (hy_nn e) (Nat.cast_nonneg (α :=ℚ) (W.edgeLen e)))
     ⟨jy,Ay jy,mul_pos Y5 (Nat.cast_pos.mpr (W.edgeLen_pos jy))⟩
   exact ne_of_gt G KL
 · intro hno
   let M:Fn K.numFaces->Fn (K.numEdges+1)->ℚ:=fun f col=>Fin.lastCases (-1:ℚ)
     (fun e=>((if K.leftFace (e,false)=some f then(1:ℚ) else 0)+
       (if K.leftFace (e,true)=some f then(1:ℚ) else 0))) col
   have XH:∀(y:Fn K.numFaces->ℚ) (e:Fn K.numEdges),
    ∑ f:Fn K.numFaces,y f*M f e.castSucc=K.edgeFaceLoad y e:=by
    intro y e;simp only[M,Fin.lastCases_castSucc,mul_add,En,PlanarDiskComplex.edgeFaceLoad];congr 1
    · cases K.leftFace (e,false)<;>simp
    · cases K.leftFace (e,true)<;>simp
   have q2:∀ y:Fn K.numFaces->ℚ,
    ∑ f:Fn K.numFaces,y f*M f (Fin.last K.numEdges)= -∑ f:Fn K.numFaces,y f:=by
    intro y;simp[M]
   rcases y6 K.numFaces (K.numEdges+1) M with
    ⟨x,Un,hx_eq⟩|⟨y,hy_nn,⟨O,J⟩⟩
   · obtain⟨D,a,_,Ya,ha_eq⟩:=JO x Un
     refine⟨{
      perimeter:=a (Fin.last K.numEdges),perimeter_pos:=Ya (Fin.last K.numEdges)
      edgeLen:=fun e=>a e.castSucc,edgeLen_pos:=fun e=>Ya e.castSucc,face_perimeter:=fun f=> ?_
     }⟩
     have h0:(D:ℚ)*∑ col:Fn (K.numEdges+1),M f col*x col=0:=by rw[hx_eq f,mul_zero]
     rw[yT,jd] at h0
     have h1 :
      (∑ e:Fn K.numEdges,(D:ℚ)*(M f e.castSucc*x e.castSucc))=
       ∑ e:Fn K.numEdges,M f e.castSucc*(a e.castSucc:ℚ):=by
      refine Bf rfl fun e _=> ?_
      rw[←mul_assoc,mul_comm (D:ℚ) (M f e.castSucc),mul_assoc,ha_eq e.castSucc]
     have h2 :
      (D:ℚ)*(M f (Fin.last K.numEdges)*x (Fin.last K.numEdges))= -(a (Fin.last K.numEdges):ℚ):=by
      simp only[M,Fin.lastCases_last,neg_one_mul,mul_neg,ha_eq (Fin.last K.numEdges)]
     rw[h1,h2] at h0
     have h3 :
      (∑ e:Fn K.numEdges,M f e.castSucc*(a e.castSucc:ℚ))=
       ∑ d∈Finset.univ.filter (fun d=>K.leftFace d=some f),(a d.1.castSucc:ℚ):=by
      rw[Finset.sum_filter,Fintype.sum_prod_type];refine Bf rfl fun e _=> ?_
      rw[Fintype.sum_bool,add_comm];simp[M,add_mul]
     rw[h3] at h0
     have hq :
      (∑ d∈Finset.univ.filter (fun d=>K.leftFace d=some f),(a d.1.castSucc:ℚ))=
       (a (Fin.last K.numEdges):ℚ):=eq_of_sub_eq_zero (by rwa[Ef])
     rw[←y7 _ _] at hq;exact Nat.cast_injective hq
   · exfalso
     have B:∀ e:Fn K.numEdges,0≤K.edgeFaceLoad y e:=fun e=>by
      rw[←XH y e];exact hy_nn e.castSucc
     have W3:∑ f:Fn K.numFaces,y f≤0:=by
      have h:=hy_nn (Fin.last K.numEdges);rw[q2 y] at h;exact neg_nonneg.mp h
     rcases lt_or_eq_of_le W3 with o|l
     · let c:ℚ:=(-∑ f:Fn K.numFaces,y f)/(K.numFaces:ℚ)
       have C:(0:ℚ)<(K.numFaces:ℚ):=Nat.cast_pos.mpr K.faces_pos
       have r:0<c:=div_pos (neg_pos.mpr o) C;let y':Fn K.numFaces->ℚ:=fun f=>y f+c
       have I:∑ f:Fn K.numFaces,y' f=0:=by
        simp only[y',En,Finset.sum_const,Finset.card_univ,Cz,nsmul_eq_mul]
        rw[mul_div_cancel₀ _ (ne_of_gt C),add_neg_cancel]
       have P:∀ e:Fn K.numEdges,0≤K.edgeFaceLoad y' e:=by
        intro e
        have Va:K.edgeFaceLoad y e≤K.edgeFaceLoad y' e:=by
         dsimp only[PlanarDiskComplex.edgeFaceLoad,y'];refine add_le_add ?_ ?_
         · cases K.leftFace (e,false)
           · exact le_rfl
           · exact le_add_of_nonneg_right (le_of_lt r)
         · cases K.leftFace (e,true)
           · exact le_rfl
           · exact le_add_of_nonneg_right (le_of_lt r)
        exact le_trans (B e) Va
       obtain⟨d₀,Jr⟩:=K.face_surj ⟨0,K.faces_pos⟩
       have H:0<K.edgeFaceLoad y' d₀.1:=by
        have hgt:K.edgeFaceLoad y d₀.1<K.edgeFaceLoad y' d₀.1:=by
         dsimp only[PlanarDiskComplex.edgeFaceLoad,y']
         rcases d₀ with⟨jy,false|true⟩
         · rw[Jr];refine add_lt_add_of_lt_of_le (lt_add_of_pos_right _ r) ?_
           cases K.leftFace (jy,true)
           · exact le_rfl
           · exact le_add_of_nonneg_right (le_of_lt r)
         · rw[Jr];refine add_lt_add_of_le_of_lt ?_ (lt_add_of_pos_right _ r)
           cases K.leftFace (jy,false)
           · exact le_rfl
           · exact le_add_of_nonneg_right (le_of_lt r)
        exact lt_of_le_of_lt (B d₀.1) hgt
       exact hno ⟨y',I,P,⟨d₀.1,H⟩⟩
     · refine hno ⟨y,l,B,?_⟩;revert J;refine Fin.lastCases ?_ ?_ O
       · intro hbad;rw[q2 y,l,neg_zero] at hbad;exact False.elim (lt_irrefl 0 hbad)
       · intro jy Y5;rw[XH y jy] at Y5;exact⟨jy,Y5⟩
private def realizable_to_equalPerimeter {K : Ah} (R : Ai K) :Aj K where
 perimeter:=R.relLen
 perimeter_pos:=R.cycReduced.1
 edgeLen:=R.edgeLen
 edgeLen_pos:=R.edgeLen_pos
 face_perimeter:=R.face_perimeter
private lemma zf {n : ℕ} (a : FL n) : freeLiteralInv (freeLiteralInv a)=a:=by
 rcases a with⟨g,b⟩
 simp[freeLiteralInv]
private lemma qJ {n : ℕ} (a : FL n) : freeLiteralInv a≠a:=by
 rcases a with⟨g,false|true⟩<;>simp[freeLiteralInv]
private def zJ {n : ℕ} (L : ℕ) (u : ℕ → FL n) :Prop:= 0<L∧ (∀ i:ℕ,u (i+L)=u i)∧
  (∀ i:ℕ,u (i+1)≠freeLiteralInv (u i))
private lemma qj {n L : ℕ} {u : ℕ → FL n} (hu : zJ L u) (i : ℕ) :u (i%L)=u i:=by
 have Je:∀ q r:ℕ,u (r+L*q)=u r:=by
  intro q
  induction q with
  | zero=>intro r;simp
  | succ q ih=>
   intro r;rw[Nat.mul_succ,←Nat.add_assoc,hu.2.1,ih]
 have h:=Je (i/L) (i%L);rw[Nat.mod_add_div] at h;exact h.symm
private lemma jQ {n L : ℕ} {u : ℕ → FL n} (hu : zJ L u) {i j : ℕ} (h : i % L = j % L) :u i=u j:=by
 rw[←qj hu i,h,qj hu j]
private lemma Jv {n L : ℕ} {w : ZM L → FL n}
 (hw : IsCyclicallyReducedWord w) :zJ L (fun i=>w (i:ZM L)):=by
 refine⟨hw.1,fun i=> ?_,fun i=> ?_⟩
 · simp[Nat.cast_add]
 · simpa[Nat.cast_add] using hw.2 (i:ZM L)
private lemma q4 {n L : ℕ} {u : ℕ → FL n} (hu : zJ L u) (i : ℕ) :u i≠freeLiteralInv (u (i+1)):=by
 intro qr;apply hu.2.2 i
 rw[qr,zf]
private lemma J7 {n L : ℕ} {u : ℕ → FL n} (hu : zJ L u) (s : ℕ) :zJ L (fun i=>u (i+s)):=by
 refine⟨hu.1,fun i=> ?_,fun i=> ?_⟩
 · dsimp only;rw[show i+L+s=i+s+L by omega,hu.2.1]
 · dsimp only;rw[show i+1+s=i+s+1 by omega];exact hu.2.2 (i+s)
private lemma Qw {n L : ℕ} {u : ℕ → FL n} (hu : zJ L u) (M : ℕ) : zJ L (fun i=>u ((M+L-i%L)%L)):=by
 have hL:0<L:=hu.1;refine⟨hL,fun i=> ?_,fun i=> ?_⟩
 · dsimp only;rw[Ap]
 · dsimp only;rw[qj hu,qj hu];have hi:i%L<L:=An i hL
   by_cases q2:i%L+1=L
   · have hm:(i+1)%L=0:=by
      rw[←Eo,q2,A3]
     rw[hm,show M+L-0=M+L by omega,show M+L-i%L=M+1 by omega,hu.2.1];exact q4 hu M
   · have hm:(i+1)%L=i%L+1:=by
      rw[←Eo,Ao (by omega)]
     rw[hm,show M+L-i%L=(M+L-(i%L+1))+1 by omega];exact q4 hu (M+L-(i%L+1))
private lemma zB {n L : ℕ} {u : ℕ → FL n} (hu : zJ L u) (A B k : ℕ) (hk : 1 ≤ k)
 (l : ∀ t : ℕ, t < k → u (A + t) = freeLiteralInv (u (B + L - 1 - t))) :
 2*k+1≤(B+L-A%L)%L:=by
 have hL:0<L:=hu.1;set d:ℕ:=(B+L-A%L)%L;have ga:d<L:=An _ hL
 have o:∀ t:ℕ,t<k->t≤d->u (B+L-1-t)=u (A+d+L-1-t):=by
  intro t _ _;apply jQ hu
  have hA:A%L<L:=An A hL
  have h1:(B+L)%L=(A+d)%L:=by
   have UR:(A%L+d)%L=B%L:=by
    have qk:A%L+(B+L-A%L)=B+L:=by omega
    calc
     (A%L+d)%L=(A%L+(B+L-A%L))%L:=Nat.add_mod_mod _ _ _
     _ = (B+L)%L:=by rw[qk]
     _ = B%L:=Ap B L
   rw[Ap,←Eo,UR]
  have h2:(B+L-1-t+(1+t))%L=(A+d+L-1-t+(1+t))%L:=by
   rw[show B+L-1-t+(1+t)=B+L by omega,show A+d+L-1-t+(1+t)=A+d+L by omega,Ap,Ap,←h1,Ap]
  exact ja hL h2
 by_contra jW
 by_cases dq:d=0
 · have h0:=l 0 (by omega);rw[o 0 (by omega) (by omega),dq,show A+0+L-1-0=A+L-1 by omega] at h0
   have h1:u (A+L)=freeLiteralInv (u (A+L-1)):=by
     have hA:u (A+L)=u A:=hu.2.1 A;rw[hA];simpa using h0
   rw[show A+L=(A+L-1)+1 by omega] at h1;exact hu.2.2 (A+L-1) h1
 · by_cases d3:d%2=1
   · let q:ℕ:=d/2;have hq:q<k:=by omega
     have XG:q≤d:=by omega
     have h0:=l q hq;rw[o q hq XG,show A+d+L-1-q=A+q+L by omega,hu.2.1] at h0
     exact qJ (u (A+q)) h0.symm
   · let q:ℕ:=d/2-1;have hq:q<k:=by omega
     have XG:q≤d:=by omega
     have h0:=l q hq;rw[o q hq XG,show A+d+L-1-q=(A+q+1)+L by omega,hu.2.1] at h0
     exact q4 hu (A+q) h0
private lemma Jw : ∀(r:ℕ) {α :Type} (f:ℕ-> α) (s:ℕ), 1≤s->s<r-> (∀ i:ℕ,i+s<r->f (i+s)=f i)->
  (∀ i:ℕ,r-s≤ i-> i<r->f i=f (i-(r-s)))->f (r-s)=f 0:=by
 intro r
 induction r using Nat.strong_induction_on with
 | h r ih=>
  intro α f s X4 dS hup hdn;set t:ℕ:=r-s;rcases lt_trichotomy s t with jW|qr|hgt
  · have l:=ih t (by omega) f s X4 (by omega)
      (fun i hi=>hup i (by omega))
      (fun i Vy WI=>by
        have h1:=hup i (by omega);have h2:=hdn (i+s) (by omega) (by omega);rw[←h1,h2]
        congr 1;omega)
    rw[show t=t-s+s by omega,hup (t-s) (by omega),l]
  · have h0:=hup 0 (by omega);simpa[←qr] using h0
  · have Qe:s-(s-t)=t:=by omega
    have l:=ih s (by omega) f (s-t) (by omega) (by omega)
      (fun i hi=>by
       have h1:=hup i (by omega);have h2:=hdn (i+s) (by omega) (by omega);rw[←h1,h2]
       congr 1;omega)
      (fun i Vy WI=>by
       have o:t≤ i:=by simpa only[Qe] using Vy
       rw[Qe]
       exact hdn i o (Nat.lt_trans WI dS))
    rwa[Qe] at l
private lemma jF {n L : ℕ} {u : ℕ → FL n} (hu : zJ L u) (qo jK zj x y z : ℕ)
 (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
 (h₀₁ : ∀ t < x, u (qo + t) = freeLiteralInv (u (jK + L - 1 - t)))
 (h₁₂ : ∀ t < y, u (jK + t) = freeLiteralInv (u (zj + L - 1 - t)))
 (J0 : ∀ t < z, u (zj + t) = freeLiteralInv (u (qo + L - 1 - t))) :
 x+y+z+2≤L:=by
 have hL:0<L:=hu.1;set zN:ℕ:=(jK+L-qo%L)%L;set zL:ℕ:=(zj+L-jK%L)%L;set zO:ℕ:=(qo+L-zj%L)%L
 have UX:2*x+1≤zN:=zB hu qo jK x hx h₀₁;have Um:2*y+1≤zL:=zB hu jK zj y hy h₁₂
 have UQ:2*z+1≤zO:=zB hu zj qo z hz J0;have Vp:zN<L:=An _ hL;have Vt:zL<L:=An _ hL
 have Vw:zO<L:=An _ hL
 have JF:(zN+zL+zO)%L=0:=by
  have h0:qo%L<L:=An qo hL;have h1:jK%L<L:=An jK hL;have h2:zj%L<L:=An zj hL
  have Gv:(qo%L+zN)%L=jK%L:=by rw[Nat.add_mod_mod,show qo%L+(jK+L-qo%L)=jK+L by omega,Ap]
  have Q2:(jK%L+zL)%L=zj%L:=by rw[Nat.add_mod_mod,show jK%L+(zj+L-jK%L)=zj+L by omega,Ap]
  have Zs:(zj%L+zO)%L=qo%L:=by rw[Nat.add_mod_mod,show zj%L+(qo+L-zj%L)=qo+L by omega,Ap]
  have fZ:(qo%L+(zN+zL+zO))%L=qo%L:=by
   calc
    (qo%L+(zN+zL+zO))%L
     = (qo%L+zN+zL+zO)%L:=by congr 1;rw[←Ee (qo%L),←Ee (qo%L)]
    _ = ((jK%L+zL)%L+zO)%L:=by rw[←Gv,Eo (qo%L+zN) L zL,Eo (qo%L+zN+zL) L zO]
    _ = qo%L:=by rw[Q2,Zs]
  set s:ℕ:=(zN+zL+zO)%L;have R3:s<L:=An _ hL;have XZ:(qo%L+s)%L=qo%L:=by rwa[Nat.add_mod_mod]
  by_cases YI:qo%L+s<L
  · rw[Ao YI] at XZ;omega
  · have qk:qo%L+s=qo%L+s-L+L:=by omega
    have Ug:(qo%L+s)%L=qo%L+s-L:=by
     calc
      (qo%L+s)%L=(qo%L+s-L+L)%L:=cA (· %L) qk
      _ = qo%L+s-L:=by rw[Ap,Ao (by omega)]
    rw[Ug] at XZ;omega
 have W3:zN+zL+zO≤2*L:=by
  have hq:zN+zL+zO=L*((zN+zL+zO)/L):=by
   have h:=Nat.mod_add_div (zN+zL+zO) L;rw[JF,Ey] at h;exact h.symm
  have fR:zN+zL+zO<L*3:=by omega
  have XG:(zN+zL+zO)/L≤2:=by
   by_contra hgt;have l:3≤(zN+zL+zO)/L:=by omega
   have:L*3≤L*((zN+zL+zO)/L):=Nat.mul_le_mul_left L l
   omega
  calc
   zN+zL+zO=L*((zN+zL+zO)/L):=hq
   _ ≤ L*2:=Nat.mul_le_mul_left L XG
   _ = 2*L:=By L 2
 omega
private lemma jD {n : ℕ} {m : ℕ} (hm : 2 ≤ m) {u : ℕ → FL n} (hu : zJ (3 * m + 2) u) (qo jK zj : ℕ)
 (h₀₁ : ∀ t < m, u (qo + t) = freeLiteralInv (u (jK + (3 * m + 2) - 1 - t)))
 (h₁₂ : ∀ t < m, u (jK + t) = freeLiteralInv (u (zj + (3 * m + 2) - 1 - t)))
 (J0 : ∀ t < m, u (zj + t) = freeLiteralInv (u (qo + (3 * m + 2) - 1 - t))) :
 False:=by
 set L:ℕ:=3*m+2;have hL:0<L:=by omega
 set zN:ℕ:=(jK+L-qo%L)%L;set zL:ℕ:=(zj+L-jK%L)%L;set zO:ℕ:=(qo+L-zj%L)%L
 have UX:2*m+1≤zN:=zB hu qo jK m (by omega) h₀₁;have Um:2*m+1≤zL:=zB hu jK zj m (by omega) h₁₂
 have UQ:2*m+1≤zO:=zB hu zj qo m (by omega) J0;have Vp:zN<L:=An _ hL;have Vt:zL<L:=An _ hL
 have Vw:zO<L:=An _ hL
 have JF:(zN+zL+zO)%L=0:=by
   have h0:qo%L<L:=An qo hL;have h1:jK%L<L:=An jK hL;have h2:zj%L<L:=An zj hL
   have Gv:(qo%L+zN)%L=jK%L:=by rw[Nat.add_mod_mod,show qo%L+(jK+L-qo%L)=jK+L by omega,Ap]
   have Q2:(jK%L+zL)%L=zj%L:=by rw[Nat.add_mod_mod,show jK%L+(zj+L-jK%L)=zj+L by omega,Ap]
   have Zs:(zj%L+zO)%L=qo%L:=by rw[Nat.add_mod_mod,show zj%L+(qo+L-zj%L)=qo+L by omega,Ap]
   have fZ:(qo%L+(zN+zL+zO))%L=qo%L:=by
    calc
     (qo%L+(zN+zL+zO))%L
      = (qo%L+zN+zL+zO)%L:=by congr 1;rw[←Ee (qo%L),←Ee (qo%L)]
     _ = ((jK%L+zL)%L+zO)%L:=by rw[←Gv,Eo (qo%L+zN) L zL,Eo (qo%L+zN+zL) L zO]
     _ = qo%L:=by rw[Q2,Zs]
   set s:ℕ:=(zN+zL+zO)%L;have R3:s<L:=An _ hL;have XZ:(qo%L+s)%L=qo%L:=by rwa[Nat.add_mod_mod]
   by_cases YI:qo%L+s<L
   · rw[Ao YI] at XZ;omega
   · have qk:qo%L+s=qo%L+s-L+L:=by omega
     have Ug:(qo%L+s)%L=qo%L+s-L:=by
      calc
       (qo%L+s)%L=(qo%L+s-L+L)%L:=cA (· %L) qk
       _ = qo%L+s-L:=by rw[Ap,Ao (by omega)]
     rw[Ug] at XZ;omega
 have QO:zN+zL+zO=2*L:=by
   have Kv:6*m+3≤zN+zL+zO:=by omega
   have hq:zN+zL+zO=L*((zN+zL+zO)/L):=by
    have h:=Nat.mod_add_div (zN+zL+zO) L;rw[JF,Ey] at h;exact h.symm
   have h2:(zN+zL+zO)/L=2:=by
    have C:(zN+zL+zO)/L≤2:=by
     by_contra hgt
     have:L*3≤L*((zN+zL+zO)/L):=Nat.mul_le_mul_left L (by omega)
     omega
    have B:2≤(zN+zL+zO)/L:=by
     by_contra jW
     have:L*((zN+zL+zO)/L)≤L*1:=Nat.mul_le_mul_left L (by omega)
     omega
    omega
   rw[hq,h2];omega
 have G :
    ∀(JL:ℕ) (v:ℕ->FL n),zJ L v->(∀ t<m,v t=freeLiteralInv (v (2*m-t)))->
     (∀ t<m,v (2*m+1+t)=freeLiteralInv (v (m-1-t)))->
     (∀ t<m,v (m+t)=freeLiteralInv (v (3*m+1-t)))->
     False:=by
   intro _ v hv Q2 Zs YT
   have ha:v (m+1)=freeLiteralInv (v (3*m)):=by
    simpa[show 3*m+1-1=3*m by omega] using YT 1 (by omega)
   have hb:v (m-1)=freeLiteralInv (v (m+1)):=by
    simpa[show 2*m-(m-1)=m+1 by omega] using Q2 (m-1) (by omega)
   have hc:v (3*m)=freeLiteralInv (v 0):=by
    simpa[show 2*m+1+(m-1)=3*m by omega,show m-1-(m-1)=0 by omega] using Zs (m-1) (by omega)
   have hd:v (2*m)=freeLiteralInv (v 0):=by
    have h0:=cA freeLiteralInv (Q2 0 (by omega));simpa[zf] using h0.symm
   have he:v (2*m+1)=freeLiteralInv (v (m-1)):=by simpa using Zs 0 (by omega)
   rw[hb,ha,zf,hc,zf] at he;have Jh:v (2*m+1)=freeLiteralInv (v (2*m)):=by rw[hd,zf,he]
   exact hv.2.2 (2*m) Jh
 have q :
    ∀ jt j3 yu:ℕ,(j3+L-jt%L)%L=2*m+1->(yu+L-j3%L)%L=2*m+1->
     (∀ t<m,u (jt+t)=freeLiteralInv (u (j3+L-1-t)))->
     (∀ t<m,u (j3+t)=freeLiteralInv (u (yu+L-1-t)))->
     (∀ t<m,u (yu+t)=freeLiteralInv (u (jt+L-1-t)))->
     False:=by
   intro jt j3 yu S2 R4 g1 g2 g3;let v:ℕ->FL n:=fun i=>u (i+jt);have hv:zJ L v:=J7 hu jt
   have o:j3%L=(jt+(2*m+1))%L:=by
    have gB:jt%L<L:=An jt hL;rw[←Eo,←S2,Nat.add_mod_mod,show jt%L+(j3+L-jt%L)=j3+L by omega,Ap]
   have r:yu%L=(jt+m)%L:=by
    have SL:j3%L<L:=An j3 hL
    have Xt:yu%L=(j3%L+(2*m+1))%L:=by rw[←R4,Nat.add_mod_mod,show j3%L+(yu+L-j3%L)=yu+L by omega,Ap]
    rw[Xt,o,Eo,show jt+(2*m+1)+(2*m+1)=jt+m+L by omega,Ap]
   have l:∀ x y:ℕ,x%L=y%L->u x=u y:=fun x y h=>jQ hu h
   refine G jt v hv (fun t ht=> ?_) (fun t ht=> ?_) (fun t ht=> ?_)
   · dsimp only[v];rw[show t+jt=jt+t by omega,g1 t ht];congr 1;apply l
     have:(j3+L-1-t+(1+t))%L=(2*m-t+jt+(1+t))%L:=by
      rw[show j3+L-1-t+(1+t)=j3+L by omega,Ap,o,show 2*m-t+jt+(1+t)=jt+(2*m+1) by omega]
     exact ja hL this
   · dsimp only[v]
     have hl:u (2*m+1+t+jt)=u (j3+t):=by
      apply l
      rw[show 2*m+1+t+jt=jt+(2*m+1)+t by omega,←Eo (jt+(2*m+1)),←o,Eo]
     rw[hl,g2 t ht];congr 1;apply l
     have:(yu+L-1-t+(1+t))%L=(m-1-t+jt+(1+t))%L:=by
      rw[show yu+L-1-t+(1+t)=yu+L by omega,Ap,r,show m-1-t+jt+(1+t)=jt+m by omega]
     exact ja hL this
   · dsimp only[v]
     have hl:u (m+t+jt)=u (yu+t):=by
      apply l
      rw[show m+t+jt=jt+m+t by omega,←Eo (jt+m),←r,Eo]
     rw[hl,g3 t ht];congr 1;apply l
     rw[show 3*m+1-t+jt=jt+L-1-t by omega]
 have Wf : (zN=2*m+1∧zL=2*m+1)∨(zL=2*m+1∧zO=2*m+1)∨(zO=2*m+1∧zN=2*m+1):=by omega
 rcases Wf with⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩
 · exact q qo jK zj h1 h2 h₀₁ h₁₂ J0
 · exact q jK zj qo h1 h2 h₁₂ J0 h₀₁
 · exact q zj qo jK h1 h2 J0 h₀₁ h₁₂
private def jl {n : ℕ} (L m zj ze : ℕ) (u : ℕ → FL n) :Prop:= zJ L u∧ 2*m+1≤zj∧zj<L∧1≤ze∧ze<L∧ze≠zj∧
  (∀ t<m,u t=freeLiteralInv (u (zj-1-t)))∧
  (∀ t<m,u (zj+t)=u (ze+t))∧
  (∀ t<m,u (L-1-t)=u (ze+L-1-t))
private lemma yY {n L m zj ze : ℕ} {u : ℕ → FL n} (h : jl L m zj ze u) (hp : ze < zj) :
 jl L m zj (zj-ze) (fun i=>u ((zj-1+L-i%L)%L)):=by
 rcases h with⟨hu,JT,YW,qU,_,_,Q2,Zs,YT⟩
 have hL:0<L:=hu.1;let v:ℕ->FL n:=fun i=>u ((zj-1+L-i%L)%L);have hv:zJ L v:=Qw hu (zj-1)
 have l:∀ x:ℕ,x<L->v x=u (zj-1+L-x):=by intro x hx;dsimp only[v];rw[qj hu,Ao hx]
 have o:∀ x:ℕ,x<zj->v x=u (zj-1-x):=by
  intro x hx;rw[l x (by omega),show zj-1+L-x=zj-1-x+L by omega,hu.2.1]
 refine⟨hv,JT,YW,by omega,by omega,by omega,?_,?_,?_⟩
 · intro t ht;change v t=freeLiteralInv (v (zj-1-t))
   rw[o t (by omega),o (zj-1-t) (by omega),show zj-1-(zj-1-t)=t by omega,Q2 t ht,zf]
 · intro t ht;change v (zj+t)=v (zj-ze+t);have h3:=YT t ht
   by_cases US:zj+t<L
   · rw[l (zj+t) US,show zj-1+L-(zj+t)=L-1-t by omega,h3]
     by_cases qk:zj-ze+t<zj
     · rw[o (zj-ze+t) qk];apply jQ hu
       rw[show ze+L-1-t=ze-1-t+L by omega,Ap,show zj-1-(zj-ze+t)=ze-1-t by omega]
     · rw[l (zj-ze+t) (by omega)];exact cA u (by omega)
   · have RY:v (zj+t)=u (L-1-t):=by
      dsimp only[v];rw[qj hu];have q:zj+t=zj+t-L+L:=by omega
      have hm:(zj+t)%L=zj+t-L:=by
       calc
        (zj+t)%L=(zj+t-L+L)%L:=cA (· %L) q
        _ = zj+t-L:=by rw[Ap,Ao (by omega)]
      rw[hm,show zj-1+L-(zj+t-L)=L-1-t+L by omega,hu.2.1]
     rw[RY,h3]
     by_cases qk:zj-ze+t<zj
     · rw[o (zj-ze+t) qk]
       have R7:t<ze:=by
        by_contra Va
        have:zj≤zj-ze+t:=calc
          zj=zj-ze+ze:=(Bm (Bu hp)).symm
          _ ≤ zj-ze+t:=Nat.add_le_add_left (Nat.not_lt.mp Va) _
        exact Ez qk (Nat.not_lt.mpr this)
       have r:zj-1-(zj-ze+t)=ze-1-t:=by
        have QO:(ze-1-t)+(zj-ze+t)+1=zj:=calc
          (ze-1-t)+(zj-ze+t)+1
          = (ze-1-t+t+1)+(zj-ze):=by simp only[add_assoc,add_comm,add_left_comm]
          _ = ze+(zj-ze):=by rw[Bm (by omega:t≤ze-1),Bm qU]
          _ = zj:=Nat.add_sub_of_le (Bu hp)
        omega
       have B:ze+L-1-t=ze-1-t+L:=by
        have h1:∀ z b c:ℕ,z+b+1+c-1-b=z+c:=fun z b c=>by
         rw[add_right_comm (z+b) 1 c,Nat.add_sub_cancel,add_right_comm z b c,Nat.add_sub_cancel]
        have fT:ze=ze-1-t+t+1:=by rw[Bm (by omega:t≤ze-1),Bm qU]
        conv_lhs=>rw[fT]
        exact h1 (ze-1-t) t L
       rw[r,B,hu.2.1]
     · dsimp only[v];rw[qj hu]
       by_cases Gq:zj-ze+t<L
       · rw[Ao Gq];exact cA u (by omega)
       · have VC:(zj-ze+t)%L=zj-ze+t-L:=by
          calc
           (zj-ze+t)%L=(zj-ze+t-L+L)%L:=cA (· %L) (by omega)
           _ = zj-ze+t-L:=by rw[Ap,Ao (by omega)]
         rw[VC,show zj-1+L-(zj-ze+t-L)=(ze+L-1-t)+L by omega,hu.2.1]
 · intro t ht;change v (L-1-t)=v (zj-ze+L-1-t);have h2:=Zs t ht
   have hl:v (L-1-t)=u (zj+t):=by rw[l (L-1-t) (by omega),show zj-1+L-(L-1-t)=zj+t by omega]
   have hr:v (zj-ze+L-1-t)=u (ze+t):=by
    dsimp only[v];rw[qj hu]
    by_cases Va:t<zj-ze
    · have hm:(zj-ze+L-1-t)%L=zj-ze-1-t:=by
       rw[show zj-ze+L-1-t=zj-ze-1-t+L by omega,Ap,Ao (by omega)]
      rw[hm,show zj-1+L-(zj-ze-1-t)=ze+t+L by omega,hu.2.1]
    · have hm:(zj-ze+L-1-t)%L=zj-ze+L-1-t:=Ao (by omega)
      rw[hm,show zj-1+L-(zj-ze+L-1-t)=ze+t by omega]
   rw[hl,hr,h2]
private lemma Ye {m L zj ze r D s : ℕ} (_ : 1 ≤ m) (o : L ≤ 3 * m + 1 ∨ 4 ≤ m ∧ L = 3 * m + 2)
 (_ : 2 * m + 1 ≤ zj) (_ : r = L - zj) (_ : zj < L)
 (hb : (r ≤ m ∧ zj < 3 * ze) ∨ (r = m + 1 ∧ 4 ≤ m ∧ zj ≤ 3 * ze + 1 ∧ 2 ≤ ze ∧ ze ≤ m - 2))
 (_ : ze < r) (_ : m + 2 ≤ r + ze) (_ : D < ze)
 (l : D = zj - 1 - r ∨ D + ze = zj - 1 - r) (_ : 2 * s + 1 = D + ze)
 (h6 : ¬ (m = 6 ∧ L = 20 ∧ zj = 13 ∧ ze = 4))
 (h4 : ¬ (m = 4 ∧ L = 14 ∧ zj = 10 ∧ ze = 3)) :
 zj-1-s<ze+m:=by
 rcases hb with⟨_,_⟩|⟨_,_,_,_,_⟩
 · rcases l with _|_
   · clear h6 h4;omega
   · have:m≠4:=fun h=>h4 ⟨h,by clear h6 h4;omega,by clear h6 h4;omega,by clear h6 h4;omega⟩
     clear h6 h4;omega
 · rcases l with _|_
   · clear h6 h4;omega
   · have:m≠6:=fun h=>h6 ⟨h,by clear h6 h4;omega,by clear h6 h4;omega,by clear h6 h4;omega⟩
     clear h6 h4;omega
private lemma q3 {n L m zj ze : ℕ} {u : ℕ → FL n}
 (hm : 1 ≤ m) (hL_bound : L ≤ 3 * m + 1 ∨ (4 ≤ m ∧ L = 3 * m + 2))
 (h : jl L m zj ze u) (G : zj < ze ∨ 2 * ze ≤ zj) :False:=by
 rcases h with⟨hu,JT,YW,qU,bP,QB,Q2,Zs,YT⟩
 set r:ℕ:=L-zj;have GG:1≤r:=by omega
 have gy:r≤m+1:=by omega
 have Vs:L≤3*m+1->r≤m:=fun _=>by omega
 rcases G with hgt|KN
 · set s:ℕ:=ze-zj;have X4:1≤s:=by omega
   have dS:s<r:=by omega
   by_cases dk:r≤m∨(2≤s∧s≤m-1)
   · have Je:u (zj+(r-s))=u zj:=by
      refine Jw r (fun i=>u (zj+i)) s X4 dS
       (fun i hi=> ?_) (fun i Vy WI=> ?_)
      · have h2:=Zs i (by omega);rw[show zj+(i+s)=ze+i by omega,h2]
      · have ht:r-1-i<m:=by omega
        have h3:=YT (r-1-i) ht;have hl:L-1-(r-1-i)=zj+i:=by omega
        have Xx:ze+L-1-(r-1-i)=zj+(i-(r-s))+L:=by omega
        rw[hl,Xx,hu.2.1] at h3;exact h3
     have US:u zj=u 0:=by
      have h2:=Zs (r-s) (by omega);rw[Je,show ze+(r-s)=0+L by omega,hu.2.1] at h2;exact h2
     have h0:=Q2 0 (by omega);rw[←US,Nat.sub_zero] at h0
     exact hu.2.2 (zj-1) (by rw[show zj-1+1=zj by omega,h0])
   · have GF:4≤m:=by omega
     have GR:s=1∨s=m:=by omega
     rcases GR with P|b3
     · have H:∀ i:ℕ,i≤m->u (zj+i)=u zj:=by
        intro i
        induction i with
        | zero=>intro _;rfl
        | succ i ih=>
         intro hi;have h2:=Zs i (by omega);rw[show ze+i=zj+(i+1) by omega] at h2;rw[←h2,
          ih (by omega)]
       have h3:=YT (m-1) (by omega)
       have q2:u (L-1)=u (zj-1):=by
         have Rx:=H m (by omega);have dO:=H 1 (by omega);have gr:=YT 1 (by omega)
         rw[show L-1-1=zj+m-1 by omega,show ze+L-1-1=zj-1+L by omega,hu.2.1] at gr
         have dI:=H (m-1) (by omega)
         rw[show L-1=zj+m by omega,Rx,←dI,show zj+(m-1)=zj+m-1 by omega,gr]
       clear h3;have h0:=Q2 0 (by omega);rw[show zj-1-0=zj-1 by omega,←q2] at h0
       have Jh:u (L-1+1)=freeLiteralInv (u (L-1)):=by rw[show L-1+1=0+L by omega,hu.2.1,h0]
       exact hu.2.2 (L-1) Jh
     · have H:∀ i:ℕ,i≤m->u (L-1-i)=u (L-1):=by
        intro i
        induction i with
        | zero=>intro _;rfl
        | succ i ih=>
         intro hi;have h3:=YT i (by omega);rw[show ze+L-1-i=L-1-(i+1)+L by omega,hu.2.1] at h3
         rw[←h3,ih (by omega)]
       have h2:=Zs 1 (by omega);rw[show ze+1=0+L by omega,hu.2.1] at h2
       have dF:u 0=u zj:=by
         rw[←h2,show zj+1=L-1-(m-1) by omega,H (m-1) (by omega),
           ←H m (by omega),show L-1-m=zj by omega]
       have h0:=Q2 0 (by omega);rw[dF,Nat.sub_zero] at h0
       have Jh:u (zj-1+1)=freeLiteralInv (u (zj-1)):=by rw[show zj-1+1=zj by omega,h0]
       exact hu.2.2 (zj-1) Jh
 · by_cases gH:r≤ze∧ze≤m
   · have Zk:=zB hu (L-ze) zj ze qU (fun t ht=>by
      have h3:=YT (ze-1-t) (by omega)
      rw[show L-1-(ze-1-t)=L-ze+t by omega,show ze+L-1-(ze-1-t)=t+L by omega,hu.2.1] at h3
      rw[h3,Q2 t (by omega)];congr 1
      rw[show zj+L-1-t=zj-1-t+L by omega,hu.2.1])
     rw[Ao (show L-ze<L by omega),show zj+L-(L-ze)=ze-r+L by omega,Ap,
      Ao (show ze-r<L by omega)] at Zk
     omega
   · by_cases d8:m+1≤ze
     · set k:ℕ:=2*m-ze;have hk:1≤k:=by omega
       by_cases e0:r≤k
       · have Zk:=zB hu (L-m) (zj+m-ze) k hk (fun t ht=>by
          have h3:=YT (m-1-t) (by omega)
          rw[show L-1-(m-1-t)=L-m+t by omega,show ze+L-1-(m-1-t)=ze-m+t+L by omega,hu.2.1] at h3
          rw[h3,Q2 (ze-m+t) (by omega)];congr 1
          rw[show zj+m-ze+L-1-t=zj-1-(ze-m+t)+L by omega,hu.2.1])
         rw[Ao (show L-m<L by omega),show zj+m-ze+L-(L-m)=k-r+L by omega,Ap,
          Ao (show k-r<L by omega)] at Zk
         omega
       · have bH:ze=m+1∧r=m∧zj=2*m+2∧4≤m:=by omega
         rcases bH with⟨fT,_,fX,_⟩
         have Xm:∀ t<m,u (m+1+t)=u (1+t):=by
          intro t ht;have h2:=Zs t ht;have h3:=YT (m-1-t) (by omega);rw[fX,fT] at h2
          rw[show L-1-(m-1-t)=2*m+2+t by omega,show ze+L-1-(m-1-t)=1+t+L by omega,hu.2.1] at h3
          rw[←h2,h3]
         have ha:u (m+1)=u 1:=by simpa using Xm 0 (by omega)
         have hb:u (2*m)=u m:=by
           simpa[show m+1+(m-1)=2*m by omega,show 1+(m-1)=m by omega] using Xm (m-1) (by omega)
         have hc:u 1=freeLiteralInv (u (2*m)):=by
           simpa[show zj-1-1=2*m by omega] using Q2 1 (by omega)
         rw[hc,hb] at ha;exact hu.2.2 m ha
     · have Wc:ze<r:=by omega
       have T:∀ a:ℕ,1≤a->a≤m->u (L-a)=u ((ze-a%ze)%ze):=by
        intro a
        induction a using Nat.strong_induction_on with
        | h a ih=>
         intro WX Ga;have h3:=YT (a-1) (by omega);rw[show L-1-(a-1)=L-a by omega] at h3
         by_cases K6:a≤ze
         · rw[h3,show ze+L-1-(a-1)=ze-a+L by omega,hu.2.1]
           by_cases SA:a=ze
           · subst SA;simp
           · rw[Ao (show a<ze by omega),Ao (show ze-a<ze by omega)]
         · rw[h3,show ze+L-1-(a-1)=L-(a-ze) by omega,ih (a-ze) (by omega) (by omega) (by omega)]
           congr 2
           conv_rhs=>rw[←Bm (show ze≤a by omega),Ap]
       by_cases dw:r+ze≤m+1
       · set q:ℕ:=(r+ze-1)/ze
         have Ru:r≤q*ze:=by
          have ZW:(r+ze-1)%ze+ze*q=r+ze-1:=Nat.mod_add_div (r+ze-1) ze;
           have b8:(r+ze-1)%ze<ze:=An _ qU
          rw[By];omega
         have dY:q*ze<r+ze:=by
          have ZW:(r+ze-1)%ze+ze*q=r+ze-1:=Nat.mod_add_div (r+ze-1) ze;rw[By];omega
         set c:ℕ:=q*ze-r;have gJ:c<ze:=by omega
         have Sx:q*ze≤m:=by omega
         by_cases Yv:c=0
         · have B:=T r GG (by omega)
           have Si:r%ze=0:=by
            have:r=ze*q:=by rw[By];omega
            rw[this,Nat.mul_mod_right]
           rw[show L-r=zj by omega,Si,Nat.sub_zero,A3] at B;have h0:=Q2 0 (by omega);rw[←B] at h0
           exact hu.2.2 (zj-1) (by
             rw[show zj-1+1=zj by omega]
             simpa using h0)
         · have Zk:=zB hu (zj-c) zj c (by omega) (fun t ht=>by
            have WX:1≤r+c-t:=by omega
            have Ga:r+c-t≤m:=by omega
            have B:=T (r+c-t) WX Ga
            have X:(ze-(r+c-t)%ze)%ze=t:=by
             have a0:r+c-t=ze-t+ze*(q-1):=by
              have bR:1≤q:=by
               by_contra hq0;have hz:q=0:=Nat.eq_zero_of_not_pos hq0;rw[hz,zero_mul] at Ru;omega
              rw[Nat.mul_sub_left_distrib,Nat.mul_one,By ze q];omega
             rw[a0,Nat.add_mul_mod_self_left]
             by_cases QD:t=0
             · subst QD;simp
             · rw[Ao (show ze-t<ze by omega),show ze-(ze-t)=t by omega,Ao (show t<ze by omega)]
            rw[show L-(r+c-t)=zj-c+t by omega,X] at B;rw[B,Q2 t (by omega)];congr 1
            rw[show zj+L-1-t=zj-1-t+L by omega,hu.2.1])
           rw[Ao (show zj-c<L by omega),show zj+L-(zj-c)=c+L by omega,Ap,
            Ao (show c<L by omega)] at Zk
           omega
       · have o:∀ j:ℕ,j<m->r≤m+j->u (ze+j)=u ((j+ze*(m+1)-r)%ze):=by
          intro j hj I
          have O:r≤ze*(m+1):=by
           have:1*(m+1)≤ze*(m+1):=Nat.mul_le_mul_right (m+1) qU
           omega
          rw[←Zs j hj]
          by_cases d7:j<r
          · have B:=T (r-j) (by omega) (by omega);rw[show zj+j=L-(r-j) by omega,B];congr 1
            have QO:(r-j)%ze+(j+ze*(m+1)-r)%ze=if(r-j)%ze=0 then 0 else ze:=by
             have Wr:(r-j)+(j+ze*(m+1)-r)=ze*(m+1):=by omega
             have Wv:((r-j)%ze+(j+ze*(m+1)-r)%ze)%ze=0:=by rw[←Cc,Wr,Nat.mul_mod_right]
             have h1:(r-j)%ze<ze:=An _ qU;have h2:(j+ze*(m+1)-r)%ze<ze:=An _ qU
             split_ifs with hz
             · rw[hz,Ey,Ao h2] at Wv;omega
             · by_cases Sj:(r-j)%ze+(j+ze*(m+1)-r)%ze<ze
               · rw[Ao Sj] at Wv;omega
               · have Va:ze≤(r-j)%ze+(j+ze*(m+1)-r)%ze:=by omega
                 rw[←Bm Va,Ap,Ao (by omega)] at Wv;omega
            by_cases hz:(r-j)%ze=0
            · rw[Eb hz] at QO;have fJ:(j+ze*(m+1)-r)%ze=0:=by omega
              rw[hz,fJ,Nat.sub_zero,A3]
            · rw[Ea hz] at QO;have h1:(r-j)%ze<ze:=An _ qU;rw[Ao (show ze-(r-j)%ze<ze by omega)];
               omega
          · rw[show zj+j=j-r+L by omega,hu.2.1];have YI:j-r<ze:=by omega
            have JF:(j+ze*(m+1)-r)%ze=j-r:=by
             rw[show j+ze*(m+1)-r=j-r+ze*(m+1) by omega,Nat.add_mul_mod_self_left,Ao YI]
            rw[JF]
         have YZ:∀ j:ℕ,j+ze<m->r≤m+j->u (2*ze+j)=u (ze+j):=by
          intro j hj I;rw[show 2*ze+j=ze+(j+ze) by omega,o (j+ze) hj (by omega),o j (by omega) I]
          congr 1
          have O:r≤ze*(m+1):=by
           have:1*(m+1)≤ze*(m+1):=Nat.mul_le_mul_right (m+1) qU
           omega
          rw[show j+ze+ze*(m+1)-r=j+ze*(m+1)-r+ze by omega,Ap]
         by_cases SI:r≤m∧3*ze≤zj
         · have Zk:=zB hu (2*ze) (zj-ze) (m-ze) (by omega)
            (fun t ht=>by
             rw[YZ t (by omega) (by omega),Q2 (ze+t) (by omega)];congr 1
             rw[show zj-ze+L-1-t=zj-1-(ze+t)+L by omega,hu.2.1])
           rw[Ao (show 2*ze<L by omega),show zj-ze+L-2*ze=zj-3*ze+L by omega,Ap,
            Ao (show zj-3*ze<L by omega)] at Zk
           omega
         · by_cases U7:r=m+1∧3*ze+2≤zj∧2≤ze∧ze≤m-2
           · have Zk:=zB hu (2*ze+1) (zj-ze-1) (m-ze-1)
              (by omega) (fun t ht=>by
                rw[show 2*ze+1+t=2*ze+(1+t) by omega,YZ (1+t) (by omega) (by omega),
                 Q2 (ze+(1+t)) (by omega)]
                congr 1;have K6:ze+(1+t)≤zj-1:=by omega
                have Z:zj=(zj-1-(ze+(1+t)))+(ze+(1+t))+1:=by rw[Bm K6,Bm (by omega:1≤zj)]
                have R8:∀ x a b c:ℕ,x+(a+(1+b))+1-a-1+c-1-b=x+c:=fun x a b c=>by
                 have h0:x+(a+(1+b))+1=x+b+1+1+a:=by simp only[add_assoc,add_comm,add_left_comm]
                 rw[h0,Nat.add_sub_cancel,Nat.add_sub_cancel,
                  add_right_comm (x+b) 1 c,Nat.add_sub_cancel,
                  add_right_comm x b c,Nat.add_sub_cancel]
                have qk:zj-ze-1+L-1-t=zj-1-(ze+(1+t))+L:=by
                 conv_lhs=>rw[Z]
                 exact R8 (zj-1-(ze+(1+t))) ze t L
                rw[qk,hu.2.1])
             rw[Ao (show 2*ze+1<L by omega),show zj-ze-1+L-(2*ze+1)=zj-3*ze-2+L by omega,Ap,
              Ao (show zj-3*ze-2<L by omega)] at Zk
             omega
           · by_cases Wp:r=m+1∧ze=1
             · rcases Wp with⟨Xx,X3⟩
               have GF:4≤m:=by omega
               have ha:u m=u 0:=by
                have h:=o (m-1) (by omega) (by omega)
                simpa[X3,Nat.mod_one,show 1+(m-1)=m by omega] using h
               have hb:u (m-1)=u 0:=by
                have h:=o (m-2) (by omega) (by omega)
                simpa[X3,Nat.mod_one,show 1+(m-2)=m-1 by omega] using h
               have hc:u (m-1)=freeLiteralInv (u (m+1)):=by
                simpa[show zj-1-(m-1)=m+1 by omega] using Q2 (m-1) (by omega)
               rw[hb,←ha] at hc;have Jh:u (m+1)=freeLiteralInv (u m):=by rw[hc,zf]
               exact hu.2.2 m Jh
             · by_cases Wn:r=m+1∧ze=m
               · rcases Wn with⟨_,O⟩
                 have GF:4≤m:=by omega
                 have ha:u (L-1)=u (m-1):=by
                  have h:=YT 0 (by omega);simpa[O,show m+L-1-0=m-1+L by omega,hu.2.1] using h
                 have hb:u (m+1)=u 0:=by
                  have h:=o 1 (by omega) (by omega)
                  have JF:(1+m*(m+1)-r)%m=0:=by
                    rw[show 1+m*(m+1)-r=m*m by
                     rw[Nat.mul_add,Nat.mul_one];omega,Nat.mul_mod_right]
                  simpa[O,JF] using h
                 have hc:u (m-1)=freeLiteralInv (u (m+1)):=by
                  simpa[show zj-1-(m-1)=m+1 by omega] using Q2 (m-1) (by omega)
                 rw[hb,←ha] at hc
                 have Jh:u (L-1+1)=freeLiteralInv (u (L-1)):=by
                  rw[show L-1+1=0+L by omega,hu.2.1,hc,zf]
                 exact hu.2.2 (L-1) Jh
               · by_cases Xn:r=m+1∧ze=m-1
                 · rcases Xn with⟨Xx,d9⟩
                   have GF:4≤m:=by omega
                   have K9:∀ k:ℕ,k≤m-3->u k=freeLiteralInv (u (m-1-k)):=by
                    intro k hk;have hj:=o (k+2) (by omega) (by omega)
                    have JF:(k+2+ze*(m+1)-r)%ze=k:=by
                      have qk:k+2+ze*(m+1)-r=k+ze*m:=by rw[Nat.mul_add,Nat.mul_one];omega
                      rw[qk,Nat.add_mul_mod_self_left,Ao (by omega)]
                    rw[JF,show ze+(k+2)=m+1+k by omega] at hj;have he:=Q2 (m-1-k) (by omega)
                    rw[show zj-1-(m-1-k)=m+1+k by omega,hj] at he;rw[he,zf]
                   by_cases d3:m%2=0
                   · have h0:=K9 (m/2-1) (by omega);rw[show m-1-(m/2-1)=m/2-1+1 by omega] at h0
                     exact q4 hu (m/2-1) h0
                   · have h0:=K9 (m/2) (by omega);rw[show m-1-m/2=m/2 by omega] at h0
                     exact qJ (u (m/2)) h0.symm
                 · have bJ : (r≤m∧zj<3*ze)∨(r=m+1∧4≤m∧zj≤3*ze+1∧2≤ze∧ze≤m-2):=by omega
                   have RC:2≤ze:=by omega
                   set l:ℕ:=zj-1+ze*(m+1)-r
                   have gq:r≤zj-1+ze*(m+1):=by
                    have:1*(m+1)≤ze*(m+1):=Nat.mul_le_mul_right (m+1) qU
                    omega
                   set D:ℕ:=l%ze;have S:D<ze:=An _ qU
                   have Gt:D=zj-1-r∨D+ze=zj-1-r:=by
                    by_cases SU:zj-1-r<ze
                    · left;have qk:l=(zj-1-r)+ze*(m+1):=by dsimp only[l];omega
                      rw[show D=l%ze from rfl,qk,Nat.add_mul_mod_self_left,Ao SU]
                    · right;have qk:l=(zj-1-r-ze)+ze*(m+1)+ze:=by dsimp only[l];omega
                      have b2:D=zj-1-r-ze:=by
                       rw[show D=l%ze from rfl,qk,Ap,Nat.add_mul_mod_self_left,Ao (by omega)]
                      omega
                   have Y7:∀ s:ℕ,s<ze->ze≤zj-1-s->r≤m+(zj-1-s-ze)->zj-1-s<ze+m->
                     u ((l-s)%ze)=freeLiteralInv (u s):=by
                    intro s hs a3 J a2;set j:ℕ:=zj-1-s-ze;have RD:=o j (by omega) J
                    have X:(j+ze*(m+1)-r)%ze=(l-s)%ze:=by
                      have d9:r≤ze*(m+1):=by
                       have:1*(m+1)≤ze*(m+1):=Nat.mul_le_mul_right (m+1) qU
                       omega
                      have qk:l-s=j+ze*(m+1)-r+ze:=by omega
                      rw[qk,Ap]
                    rw[X,show ze+j=zj-1-s by omega] at RD;have he:=Q2 s (by omega);rw[RD] at he
                    rw[he,zf]
                   have Vl:∀ s:ℕ,s<ze->(2*s)%ze=D->(l-s)%ze=s:=by
                    intro s hs C
                    have U:s≤l:=by
                     have:1*(m+1)≤ze*(m+1):=Nat.mul_le_mul_right (m+1) qU
                     dsimp only[l];omega
                    have Wr:((l-s)%ze+s)%ze=(s+s)%ze:=by rw[Eo,Bm U,show s+s=2*s by omega,C]
                    have h1:=ja qU Wr;rwa[Nat.mod_mod,Ao hs] at h1
                   have YU :
                    ∀ s:ℕ,s+1<ze->(2*s+1)%ze=D->(l-s)%ze=s+1:=by
                    intro s hs C
                    have U:s≤l:=by
                     have:1*(m+1)≤ze*(m+1):=Nat.mul_le_mul_right (m+1) qU
                     dsimp only[l];omega
                    have Wr:((l-s)%ze+s)%ze=(s+1+s)%ze:=by rw[Eo,Bm U,show s+1+s=2*s+1 by omega,C]
                    have h1:=ja qU Wr;rwa[Nat.mod_mod,Ao hs] at h1
                   by_cases Sn:D=ze-1∧ze%2=0
                   · set s:ℕ:=ze/2-1;have ZJ:=Y7 s (by omega) (by omega) (by omega) (by omega)
                     rw[YU s (by omega) (by
                       rw[show 2*s+1=ze-1 by omega,Ao (show ze-1<ze by omega),Sn.1])] at ZJ
                     exact hu.2.2 s ZJ
                   · by_cases K4:(D+ze)%2=0
                     · set s:ℕ:=(D+ze)/2;have ZJ:=Y7 s (by omega) (by omega) (by omega) (by omega)
                       rw[Vl s (by omega) (by
                         rw[show 2*s=D+ze by omega,Ap,Ao S])] at ZJ
                       exact qJ (u s) ZJ.symm
                     · by_cases gF:m=6∧L=20∧zj=13∧ze=4
                       · have bz:u 18=u 2:=by
                          have h1:=YT 1 (by omega);have h2:=hu.2.1 2
                          rwa[show L-1-1=18 by omega,show ze+L-1-1=2+L by omega,h2] at h1
                         have dB:u 19=u 3:=by
                          have h1:=YT 0 (by omega);have h2:=hu.2.1 3
                          rwa[show L-1-0=19 by omega,show ze+L-1-0=3+L by omega,h2] at h1
                         have a1:u 5=u 2:=by
                          have h1:=Zs 1 (by omega);have h2:=YT 5 (by omega)
                          rw[show zj+1=14 by omega,show ze+1=5 by omega] at h1
                          rw[show L-1-5=14 by omega,show ze+L-1-5=18 by omega] at h2
                          exact h1.symm.trans (h2.trans bz)
                         have Q:u 6=u 3:=by
                          have h1:=Zs 2 (by omega);have h2:=YT 4 (by omega)
                          rw[show zj+2=15 by omega,show ze+2=6 by omega] at h1
                          rw[show L-1-4=15 by omega,show ze+L-1-4=19 by omega] at h2
                          exact h1.symm.trans (h2.trans dB)
                         have Y:u 3=freeLiteralInv (u 2):=by
                          have h1:=Q2 3 (by omega);have h2:=Zs 5 (by omega)
                          rw[show zj-1-3=9 by omega] at h1
                          rw[show zj+5=18 by omega,show ze+5=9 by omega,bz] at h2;rwa[h2.symm] at h1
                         exact hu.2.2 5 (by rw[Q,Y,a1])
                       · by_cases GF:m=4∧L=14∧zj=10∧ze=3
                         · have S9:u 13=u 2:=by
                            have h1:=YT 0 (by omega)
                            rwa[show L-1-0=13 by omega,show ze+L-1-0=2+L by omega,hu.2.1 2] at h1
                           have Q:u 6=u 2:=by
                            have h1:=Zs 3 (by omega)
                            rw[show zj+3=13 by omega,
                             show ze+3=6 by omega] at h1;exact h1.symm.trans S9
                           have Y:u 3=u 2:=by
                            have h1:=Zs 0 (by omega);have h2:=YT 3 (by omega)
                            rw[show zj+0=10 by omega,show ze+0=3 by omega] at h1
                            rw[show L-1-3=10 by omega,show ze+L-1-3=13 by omega] at h2
                            exact h1.symm.trans (h2.trans S9)
                           have he:=Q2 3 (by omega);rw[show zj-1-3=6 by omega,Y,Q] at he
                           exact qJ (u 2) he.symm
                         · let s:ℕ:=(D+ze-1)/2;have X7:2*s+1=D+ze:=by omega
                           have KK:zj-1-s<ze+m:=Ye hm hL_bound JT rfl YW bJ Wc (Nat.lt_of_not_ge dw)
                             S Gt X7 gF GF
                           clear gF GF;have h1:s<ze:=by clear_value s D l;omega
                           have h2:ze≤zj-1-s:=by clear_value s D l;omega
                           have h3:r≤m+(zj-1-s-ze):=by clear_value s D l;omega
                           have ZJ:=Y7 s h1 h2 h3 KK
                           rw[YU s (by clear_value s D l;omega) (by
                             rw[X7,Ap,Ao S])] at ZJ
                           exact hu.2.2 s ZJ
private lemma j7 {n L m zj ze : ℕ} {u : ℕ → FL n}
 (hm : 1 ≤ m) (hL_bound : L ≤ 3 * m + 1 ∨ (4 ≤ m ∧ L = 3 * m + 2))
 (h : jl L m zj ze u) :False:=by
 by_cases hgt:zj<ze
 · exact q3 hm hL_bound h (El hgt)
 · have jW:ze<zj:=Nat.lt_of_le_of_ne (Nat.not_lt.mp hgt) h.2.2.2.2.2.1
   by_cases KN:2*ze≤zj
   · exact q3 hm hL_bound h (Em KN)
   · exact q3 hm hL_bound (yY h jW) (Em (by omega))
private lemma pTvB {K : Ah} (R : Ai K) {v : Fn K.numVertices} {d₀ d₁ d₂ : Fn K.numEdges × Bool}
 (hlink : K.IsInteriorTrivalentLink v d₀ d₁ d₂) :
 let x:=R.edgeLen d₀.1;let y:=R.edgeLen d₁.1;let z:=R.edgeLen d₂.1;let m:=min x (min y z)
 (1≤m∧trivalentMinRelatorLength m≤R.relLen)∧((∀ f₀ f₁ f₂:Fn K.numFaces,
   K.leftFace d₀=some f₀->K.leftFace d₁=some f₁->K.leftFace d₂=some f₂->
   R.faceOrient f₀=R.faceOrient f₁->R.faceOrient f₁=R.faceOrient f₂->x+y+z+2≤R.relLen)):=by
 rcases hlink.bounded_distinct with⟨f₀,f₁,f₂,_,_,_,z2,zQ,ZQ⟩
 set L:ℕ:=R.relLen;have hL:0<L:=R.cycReduced.1;have df:NeZero L:=⟨Bv hL⟩
 have VR:K.faceNext (dartRev K.numEdges d₁)=d₀:=by
  simp only[PlanarDiskComplex.faceNext,Equiv.trans_apply]
  rw[show dartRev K.numEdges (dartRev K.numEdges d₁)=d₁ by
   rcases d₁ with⟨e,b⟩;simp[dartRev],←hlink.rot₀,Ae]
 have UM:K.faceNext (dartRev K.numEdges d₂)=d₁:=by
  simp only[PlanarDiskComplex.faceNext,Equiv.trans_apply]
  rw[show dartRev K.numEdges (dartRev K.numEdges d₂)=d₂ by
   rcases d₂ with⟨e,b⟩;simp[dartRev],←hlink.rot₁,Ae]
 have VG:K.faceNext (dartRev K.numEdges d₀)=d₂:=by
  simp only[PlanarDiskComplex.faceNext,Equiv.trans_apply]
  rw[show dartRev K.numEdges (dartRev K.numEdges d₀)=d₀ by
   rcases d₀ with⟨e,b⟩;simp[dartRev],←hlink.rot₂,Ae]
 have Ka:K.leftFace (dartRev K.numEdges d₁)=some f₀:=by
  have h:=K.leftFace_faceNext (dartRev K.numEdges d₁)
  change K.leftFace (K.faceNext (dartRev K.numEdges d₁))=_ at h;rw[VR,z2] at h;exact h.symm
 have KS:K.leftFace (dartRev K.numEdges d₂)=some f₁:=by
  have h:=K.leftFace_faceNext (dartRev K.numEdges d₂)
  change K.leftFace (K.faceNext (dartRev K.numEdges d₂))=_ at h;rw[UM,zQ] at h;exact h.symm
 have Ke:K.leftFace (dartRev K.numEdges d₀)=some f₂:=by
  have h:=K.leftFace_faceNext (dartRev K.numEdges d₀)
  change K.leftFace (K.faceNext (dartRev K.numEdges d₀))=_ at h;rw[VG,ZQ] at h;exact h.symm
 have U :
  ∀(d:Fn K.numEdges×Bool) (fa fb:Fn K.numFaces) (t:ℕ),t<R.edgeLen d.1->K.leftFace d=some fa->
   K.leftFace (dartRev K.numEdges d)=some fb->dartRelatorLabel R.relator (R.faceOrient fb)
     (R.dartStart (dartRev K.numEdges d)) (R.edgeLen d.1-1-t)=
     freeLiteralInv (dartRelatorLabel R.relator (R.faceOrient fa) (R.dartStart d) t)∧
    dartRelatorSlot (R.faceOrient fa) (R.dartStart d) t≠dartRelatorSlot (R.faceOrient fb)
      (R.dartStart (dartRev K.numEdges d)) (R.edgeLen d.1-1-t):=by
  intro⟨e,b⟩ fa fb t ht hfa hfb
  cases b with
  | false=>
   dsimp only[dartRev,Equiv.coe_fn_mk] at ht hfb ⊢;have j5:=R.shared_edge_label e fa fb t ht hfa hfb
   have JG:=R.shared_edge_reduced e fa fb t ht hfa hfb
   exact⟨j5,fun qr=>JG ⟨0,fun k=>by simp,by simp[qr]⟩⟩
  | true=>
   dsimp only[dartRev,Equiv.coe_fn_mk] at ht hfb ⊢;simp only[Bool.not_true] at hfb ⊢
   have qk:R.edgeLen e-1-t<R.edgeLen e:=by omega
   have bv:R.edgeLen e-1-(R.edgeLen e-1-t)=t:=by omega
   have j5:=R.shared_edge_label e fb fa (R.edgeLen e-1-t) qk hfb hfa
   have JG:=R.shared_edge_reduced e fb fa (R.edgeLen e-1-t) qk hfb hfa;rw[bv] at j5 JG
   refine⟨?_,fun qr=>JG ⟨0,fun k=>by simp,by simp[qr]⟩⟩;have h1:=cA freeLiteralInv j5;rw[zf] at h1
   exact h1.symm
 let JL:ZM L:=R.dartStart d₀;let G:ZM L:=R.dartStart d₁;let H:ZM L:=R.dartStart d₂
 have Xv :
  ∀(d Jo:Fn K.numEdges×Bool) (fa fb:Fn K.numFaces),K.leftFace d=some fa->
   K.leftFace (dartRev K.numEdges d)=some fb->
   K.faceNext (dartRev K.numEdges d)=Jo->
   let qa:ZM L:=R.dartStart d;let r:ZM L:=R.dartStart Jo
   (R.faceOrient fa=true->R.faceOrient fb=true->∀ t<R.edgeLen d.1,R.relator (qa+(t:ZM L))=
     freeLiteralInv (R.relator (r-1-(t:ZM L))))∧
   (R.faceOrient fa=false->R.faceOrient fb=false->∀ t<R.edgeLen d.1,R.relator (r+(t:ZM L))=
     freeLiteralInv (R.relator (qa-1-(t:ZM L))))∧
   (R.faceOrient fa=true->R.faceOrient fb=false->r≠qa∧∀ t<R.edgeLen d.1,
     R.relator (qa+(t:ZM L))=R.relator (r+(t:ZM L)))∧
   (R.faceOrient fa=false->R.faceOrient fb=true->qa≠r∧∀ t<R.edgeLen d.1,
     R.relator (qa-1-(t:ZM L))=R.relator (r-1-(t:ZM L))):=by
  intro d Jo fa fb hfa hfb Ys;have jb:=R.dartStart_faceNext (dartRev K.numEdges d) fb hfb
  have S2:(dartRev K.numEdges d).1=d.1:=rfl;rw[Ys,S2] at jb
  have Yx:∀ t<R.edgeLen d.1,((R.edgeLen d.1-1-t:ℕ):ZM L)=(R.edgeLen d.1:ZM L)-1-(t:ZM L):=by
   intro t ht;have h1:(R.edgeLen d.1-1-t)+1+t=R.edgeLen d.1:=by omega
   have h2:((R.edgeLen d.1-1-t:ℕ):ZM L)+1+(t:ZM L)=(R.edgeLen d.1:ZM L):=by
    simpa[Nat.cast_add] using cA (Nat.cast (R:=ZM L)) h1
   calc
    ((R.edgeLen d.1-1-t:ℕ):ZM L)
     = ((R.edgeLen d.1-1-t:ℕ):ZM L)+1+(t:ZM L)-1-(t:ZM L):=by simp[sub_eq_add_neg,add_assoc]
    _ = (R.edgeLen d.1:ZM L)-1-(t:ZM L):=by rw[h2]
  refine⟨?_,?_,?_,?_⟩
  · intro C l t ht;obtain⟨j5,_⟩:=U d fa fb t ht hfa hfb
    simp only[dartRelatorLabel,dartRelatorSlot,C,l,↓reduceIte] at j5;rw[Eb l] at jb
    have Js :
     R.dartStart (dartRev K.numEdges d)+((R.edgeLen d.1-1-t:ℕ):ZM L)=R.dartStart Jo-1-(t:ZM L):=by
     rw[jb,Yx t ht];simp[sub_eq_add_neg,add_assoc,add_left_comm]
    rw[Js] at j5;have h1:=cA freeLiteralInv j5;rw[zf] at h1;exact h1.symm
  · intro C l t ht;obtain⟨j5,_⟩:=U d fa fb t ht hfa hfb
    simp only[dartRelatorLabel,dartRelatorSlot,C,l,Bool.false_eq_true,↓reduceIte,zf] at j5
    rw[Ea (by simp[l])] at jb
    have Js :
       R.dartStart (dartRev K.numEdges d)-1-((R.edgeLen d.1-1-t:ℕ):ZM L)=R.dartStart Jo+(t:ZM L):=by
      rw[jb,Yx t ht];simp[sub_eq_add_neg,add_assoc,add_left_comm,add_comm]
    rw[Js] at j5;have h1:=cA freeLiteralInv j5;rw[zf] at h1;exact h1
  · intro C l;rw[Ea (by simp[l])] at jb
    have Js:∀ t<R.edgeLen d.1,R.dartStart (dartRev K.numEdges d)-1-((R.edgeLen d.1-1-t:ℕ):ZM L)=
        R.dartStart Jo+(t:ZM L):=by
      intro t ht;rw[jb,Yx t ht];simp[sub_eq_add_neg,add_assoc,add_left_comm,add_comm]
    refine⟨?_,fun t ht=> ?_⟩
    · obtain⟨_,jo⟩:=U d fa fb 0 (R.edgeLen_pos d.1) hfa hfb
      simp only[dartRelatorSlot,C,l,↓reduceIte,Bool.false_eq_true] at jo
      rw[Js 0 (R.edgeLen_pos d.1)] at jo;intro qr;apply jo
      simp[qr]
    · obtain⟨j5,_⟩:=U d fa fb t ht hfa hfb
      simp only[dartRelatorLabel,dartRelatorSlot,C,l,↓reduceIte,Bool.false_eq_true] at j5
      rw[Js t ht] at j5;have h1:=cA freeLiteralInv j5;simpa[zf] using h1.symm
  · intro C l;rw[Eb l] at jb
    have Js:∀ t<R.edgeLen d.1,R.dartStart (dartRev K.numEdges d)+((R.edgeLen d.1-1-t:ℕ):ZM L)=
      R.dartStart Jo-1-(t:ZM L):=by
     intro t ht;rw[jb,Yx t ht];simp[sub_eq_add_neg,add_assoc,add_left_comm]
    refine⟨?_,fun t ht=> ?_⟩
    · obtain⟨_,jo⟩:=U d fa fb 0 (R.edgeLen_pos d.1) hfa hfb
      simp only[dartRelatorSlot,C,l,↓reduceIte,Bool.false_eq_true] at jo
      rw[Js 0 (R.edgeLen_pos d.1)] at jo;intro qr;apply jo
      simp[qr]
    · obtain⟨j5,_⟩:=U d fa fb t ht hfa hfb
      simp only[dartRelatorLabel,dartRelatorSlot,C,l,↓reduceIte,Bool.false_eq_true,zf] at j5
      rw[Js t ht] at j5;exact j5.symm
 have O:=Xv d₁ d₀ f₁ f₀ zQ Ka VR;have I:=Xv d₂ d₁ f₂ f₁ ZQ KS UM;have J:=Xv d₀ d₂ f₀ f₂ z2 Ke VG
 let B:ℕ->FL R.numGens:=fun i=>R.relator (i:ZM L);have W6:zJ L B:=Jv R.cycReduced
 have Yc :
  R.faceOrient f₀=R.faceOrient f₁->R.faceOrient f₁=R.faceOrient f₂->
   R.edgeLen d₀.1+R.edgeLen d₁.1+R.edgeLen d₂.1+2≤L∧
   (∀ m:ℕ,2≤m->m≤R.edgeLen d₀.1->m≤R.edgeLen d₁.1->m≤R.edgeLen d₂.1->L≠3*m+2):=by
  intro Xb Xt
  have X:∀(q:ZM L) (t:ℕ),t<L->((q.val+L-1-t:ℕ):ZM L)=q-1-(t:ZM L):=by
   intro q t ht;have h1:(q.val+L-1-t)+1+t=q.val+L:=by omega
   have h3:((q.val+L-1-t+1+t:ℕ):ZM L)=((q.val+L:ℕ):ZM L):=cA Nat.cast h1
   have h2:((q.val+L-1-t:ℕ):ZM L)+1+(t:ZM L)=q:=by
    simpa[Nat.cast_add,ZMod.natCast_zmod_val] using h3
   calc
    ((q.val+L-1-t:ℕ):ZM L)
     = ((q.val+L-1-t:ℕ):ZM L)+1+(t:ZM L)-1-(t:ZM L):=by simp[sub_eq_add_neg,add_assoc]
    _ = q-1-(t:ZM L):=by rw[h2]
  have Y0:∀ d:Fn K.numEdges×Bool,∀ f:Fn K.numFaces,K.leftFace d=some f->R.edgeLen d.1≤L:=by
   intro d f hf;change R.edgeLen d.1≤R.relLen;rw[←R.face_perimeter f]
   exact Finset.single_le_sum (f:=fun d':Fn K.numEdges×Bool=>R.edgeLen d'.1)
    (fun _ _=>A2 _) (Finset.mem_filter.mpr ⟨Ay d,hf⟩)
  have d4:R.edgeLen d₀.1≤L:=Y0 d₀ f₀ z2;have d3:R.edgeLen d₁.1≤L:=Y0 d₁ f₁ zQ
  have d1:R.edgeLen d₂.1≤L:=Y0 d₂ f₂ ZQ
  cases ho:R.faceOrient f₀ with
  | true=>
   have S:R.faceOrient f₁=true:=Xb.symm.trans ho;have Y:R.faceOrient f₂=true:=Xt.symm.trans S
   have gS:∀ t<R.edgeLen d₁.1,B (G.val+t)=freeLiteralInv (B (JL.val+L-1-t)):=fun t ht=>by
    dsimp only[B];rw[Eh,Bk,X JL t (by omega)];exact O.1 S ho t ht
   have gN:∀ t<R.edgeLen d₀.1,B (JL.val+t)=freeLiteralInv (B (H.val+L-1-t)):=fun t ht=>by
    dsimp only[B];rw[Eh,Bk,X H t (by omega)];exact J.1 ho Y t ht
   have ge:∀ t<R.edgeLen d₂.1,B (H.val+t)=freeLiteralInv (B (G.val+L-1-t)):=fun t ht=>by
    dsimp only[B];rw[Eh,Bk,X G t (by omega)];exact I.1 Y S t ht
   refine⟨?_,fun m hm G1 b2 dj hLeq=> ?_⟩
   · have QO:=jF W6 G.val JL.val H.val (R.edgeLen d₁.1) (R.edgeLen d₀.1) (R.edgeLen d₂.1)
      (R.edgeLen_pos d₁.1) (R.edgeLen_pos d₀.1) (R.edgeLen_pos d₂.1) gS gN ge
     omega
   · exact jD hm (hLeq▸W6) G.val JL.val H.val
      (fun t ht=>by simpa[hLeq] using gS t (by omega))
      (fun t ht=>by simpa[hLeq] using gN t (by omega))
      (fun t ht=>by simpa[hLeq] using ge t (by omega))
  | false=>
   have S:R.faceOrient f₁=false:=Xb.symm.trans ho;have Y:R.faceOrient f₂=false:=Xt.symm.trans S
   have gK:∀ t<R.edgeLen d₁.1,B (JL.val+t)=freeLiteralInv (B (G.val+L-1-t)):=fun t ht=>by
    dsimp only[B];rw[Eh,Bk,X G t (by omega)];exact O.2.1 S ho t ht
   have gx:∀ t<R.edgeLen d₂.1,B (G.val+t)=freeLiteralInv (B (H.val+L-1-t)):=fun t ht=>by
    dsimp only[B];rw[Eh,Bk,X H t (by omega)];exact I.2.1 Y S t ht
   have gW:∀ t<R.edgeLen d₀.1,B (H.val+t)=freeLiteralInv (B (JL.val+L-1-t)):=fun t ht=>by
    dsimp only[B];rw[Eh,Bk,X JL t (by omega)];exact J.2.1 ho Y t ht
   refine⟨?_,fun m hm G1 b2 dj hLeq=> ?_⟩
   · have QO:=jF W6 JL.val G.val H.val (R.edgeLen d₁.1) (R.edgeLen d₂.1) (R.edgeLen d₀.1)
      (R.edgeLen_pos d₁.1) (R.edgeLen_pos d₂.1) (R.edgeLen_pos d₀.1) gK gx gW
     omega
   · exact jD hm (hLeq▸W6) JL.val G.val H.val
      (fun t ht=>by simpa[hLeq] using gK t (by omega))
      (fun t ht=>by simpa[hLeq] using gx t (by omega))
      (fun t ht=>by simpa[hLeq] using gW t (by omega))
 have T :
  ∀(m:ℕ) (qa r qc:ZM L),1≤m->m≤L->qc≠qa->qc≠r->(∀ t<m,R.relator (qa+(t:ZM L))=
    freeLiteralInv (R.relator (r-1-(t:ZM L))))->
   (∀ t<m,R.relator (r+(t:ZM L))=R.relator (qc+(t:ZM L)))->
   (∀ t<m,R.relator (qa-1-(t:ZM L))=R.relator (qc-1-(t:ZM L)))->
   trivalentMinRelatorLength m≤L:=by
  intro m qa r qc hm P hca hcb ge1 ge2 ge3;let zj:ℕ:=(r-qa).val;let ze:ℕ:=(qc-qa).val
  let u:ℕ->FL R.numGens:=fun i=>R.relator (qa+(i:ZM L))
  have hu:zJ L u:=by
   refine⟨hL,fun i=>by simp[u,Nat.cast_add],fun i=> ?_⟩;dsimp only[u]
   simpa[Nat.cast_add,add_assoc] using R.cycReduced.2 (qa+(i:ZM L))
  have Jp:(zj:ZM L)=r-qa:=Bk (r-qa);have Z:(ze:ZM L)=qc-qa:=Bk (qc-qa)
  have QG:zj<L:=ZMod.val_lt (r-qa);have QA:ze<L:=ZMod.val_lt (qc-qa)
  have ZI:1≤ze:=by
   by_contra h0;have hz:ze=0:=by omega
   rw[hz,Nat.cast_zero] at Z;exact hca (sub_eq_zero.mp Z.symm)
  have QB:ze≠zj:=by
   intro qr;have h1:(ze:ZM L)=(zj:ZM L):=cA Nat.cast qr;rw[Z,Jp] at h1
   exact hcb (by
    have:=cA (· +qa) h1
    simpa using this)
  have Z0:∀(k t:ℕ),t<k->((k-1-t:ℕ):ZM L)=(k:ZM L)-1-t:=by
   intro k t ht;have h1:((k-1-t+1+t:ℕ):ZM L)=(k:ZM L):=cA Nat.cast (show k-1-t+1+t=k by omega)
   have h2:((k-1-t:ℕ):ZM L)+1+(t:ZM L)=(k:ZM L):=by simpa[Nat.cast_add] using h1
   calc
    ((k-1-t:ℕ):ZM L)
     = ((k-1-t:ℕ):ZM L)+1+(t:ZM L)-1-(t:ZM L):=by simp[sub_eq_add_neg,add_assoc]
    _ = (k:ZM L)-1-(t:ZM L):=by rw[h2]
  have JT:2*m+1≤zj:=by
   have Zk:=zB hu 0 zj m hm (fun t ht=>by
    dsimp only[u];rw[Ey,Z0 (zj+L) t (by omega)];simp only[Eh,ZMod.natCast_self,add_zero,Jp]
    have G0:qa+(r-qa-1-(t:ZM L))=r-1-(t:ZM L):=by
      rw[sub_sub (_-qa),←add_sub_assoc,add_sub_cancel,sub_sub]
    rw[G0]
    exact ge1 t ht)
   simpa[Nat.mod_eq_of_lt QG] using Zk
  have Sf:jl L m zj ze u:=by
   refine⟨hu,JT,QG,ZI,QA,QB,?_,?_,?_⟩
   · intro t ht;dsimp only[u];rw[Z0 zj t (by omega),Jp]
     have G0:qa+(r-qa-1-(t:ZM L))=r-1-(t:ZM L):=by
       rw[sub_sub (_-qa),←add_sub_assoc,add_sub_cancel,sub_sub]
     rw[G0];exact ge1 t ht
   · intro t ht;dsimp only[u];simp only[Eh,Jp,Z]
     have h1:qa+(r-qa+(t:ZM L))=r+(t:ZM L):=by rw[←Ee,add_sub_cancel]
     have h2:qa+(qc-qa+(t:ZM L))=qc+(t:ZM L):=by rw[←Ee,add_sub_cancel]
     rw[h1,h2];exact ge2 t ht
   · intro t ht;dsimp only[u];rw[Z0 L t (by omega),Z0 (ze+L) t (by omega)]
     simp only[Eh,ZMod.natCast_self,add_zero,zero_sub,Z]
     have h1:qa+(-1-(t:ZM L))=qa-1-(t:ZM L):=by simp[sub_eq_add_neg,add_assoc]
     have h2:qa+(qc-qa-1-(t:ZM L))=qc-1-(t:ZM L):=by
       rw[sub_sub (_-qa),←add_sub_assoc,add_sub_cancel,sub_sub]
     rw[h1,h2];exact ge3 t ht
  dsimp only[trivalentMinRelatorLength]
  split_ifs with RP
  · by_contra jW;exact j7 hm (El (by omega)) Sf
  · by_contra jW;have Wf:L≤3*m+1∨(4≤m∧L=3*m+2):=by omega
    exact j7 hm Wf Sf
 set x:ℕ:=R.edgeLen d₀.1;set y:ℕ:=R.edgeLen d₁.1;set z:ℕ:=R.edgeLen d₂.1;set m:ℕ:=min x (min y z)
 have Un:1≤x:=R.edgeLen_pos d₀.1;have V6:1≤y:=R.edgeLen_pos d₁.1;have fQ:1≤z:=R.edgeLen_pos d₂.1
 have Q:1≤m:=by omega
 have G1:m≤x:=Nat.min_le_left _ _;have b2:m≤y:=le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
 have dj:m≤z:=le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)
 have P:m≤L:=by
  refine le_trans G1 ?_;change R.edgeLen d₀.1≤R.relLen;rw[←R.face_perimeter f₀]
  exact Finset.single_le_sum (f:=fun d:Fn K.numEdges×Bool=>R.edgeLen d.1)
   (fun _ _=>A2 _) (Finset.mem_filter.mpr ⟨Ay d₀,z2⟩)
 refine⟨⟨Q,?_⟩,?_⟩
 · cases o:R.faceOrient f₀<;>cases jn:R.faceOrient f₁<;>cases jC:R.faceOrient f₂
   · obtain⟨QO,jo⟩:=Yc (by rw[o,jn]) (by rw[jn,jC]);dsimp only[trivalentMinRelatorLength]
     split_ifs with RP
     · omega
     · have fy:=jo m (by omega) G1 b2 dj;omega
   · exact T m JL G H Q P (J.2.2.2 o jC).1.symm (I.2.2.1 jC jn).1.symm
      (fun t ht=>O.2.1 jn o t (by omega))
      (fun t ht=>((I.2.2.1 jC jn).2 t (by omega)).symm)
      (fun t ht=>(J.2.2.2 o jC).2 t (by omega))
   · exact T m H JL G Q P (I.2.2.2 jC jn).1.symm (O.2.2.1 jn o).1.symm
      (fun t ht=>J.2.1 o jC t (by omega))
      (fun t ht=>((O.2.2.1 jn o).2 t (by omega)).symm)
      (fun t ht=>(I.2.2.2 jC jn).2 t (by omega))
   · exact T m H G JL Q P (J.2.2.2 o jC).1 (O.2.2.1 jn o).1
      (fun t ht=>I.1 jC jn t (by omega))
      (fun t ht=>(O.2.2.1 jn o).2 t (by omega))
      (fun t ht=>((J.2.2.2 o jC).2 t (by omega)).symm)
   · exact T m G H JL Q P (O.2.2.2 jn o).1.symm (J.2.2.1 o jC).1.symm
      (fun t ht=>I.2.1 jC jn t (by omega))
      (fun t ht=>((J.2.2.1 o jC).2 t (by omega)).symm)
      (fun t ht=>(O.2.2.2 jn o).2 t (by omega))
   · exact T m JL H G Q P (O.2.2.2 jn o).1 (I.2.2.1 jC jn).1
      (fun t ht=>J.1 o jC t (by omega))
      (fun t ht=>(I.2.2.1 jC jn).2 t (by omega))
      (fun t ht=>((O.2.2.2 jn o).2 t (by omega)).symm)
   · exact T m G JL H Q P (I.2.2.2 jC jn).1 (J.2.2.1 o jC).1
      (fun t ht=>O.1 jn o t (by omega))
      (fun t ht=>(J.2.2.1 o jC).2 t (by omega))
      (fun t ht=>((I.2.2.2 jC jn).2 t (by omega)).symm)
   · obtain⟨QO,jo⟩:=Yc (by rw[o,jn]) (by rw[jn,jC]);dsimp only[trivalentMinRelatorLength]
     split_ifs with RP
     · omega
     · have fy:=jo m (by omega) G1 b2 dj;omega
 · intro fO dM d2 bG JM JI Xb Xt;have Y5:fO=f₀:=Au (bG.symm.trans z2)
   have KT:dM=f₁:=Au (JM.symm.trans zQ);have QH:d2=f₂:=Au (JI.symm.trans ZQ)
   subst Y5;subst KT;subst QH;exact(Yc Xb Xt).1
private lemma zT (E : ℕ) (d : Fn E × Bool) : dartRev E (dartRev E d)=d:= px rfl (Bool.not_not d.2)
private lemma Jg (E : ℕ) :(dartRev E).symm=dartRev E:=rfl
private lemma zS {α β : Type} (cyc : α → Ls β) {j3 yu : α} (ha : j3 = yu)
 {yw Qh : ℕ} (WP : yw < (cyc j3).length) (gz : Qh < (cyc yu).length) (hi : yw = Qh) :
 (cyc j3)[yw]'WP=(cyc yu)[Qh]'gz:=by
 subst ha;subst hi;rfl
private lemma jH {α β : Type} (cyc : α → Ls β) (tag : β → α) (pos : β → ℕ)
 (ju : ∀ b : β, pos b < (cyc (tag b)).length)
 (jR : ∀ b : β, (cyc (tag b))[pos b]'(ju b) = b)
 (hnodup : ∀ a : α, (cyc a).Nodup)
 {a : α} {j : ℕ} (hj : j < (cyc a).length) {b' : β}
 (Wx : b' = (cyc a)[j]'hj) (ht : tag b' = a) :pos b'=j:=by
 have h2:pos b'<(cyc a).length:=ht▸ju b'
 have h3:(cyc a)[pos b']'h2=(cyc a)[j]'hj:=(zS cyc ht.symm h2 (ju b') rfl).trans ((jR b').trans Wx)
 exact(List.Nodup.getElem_inj_iff (hnodup a)).mp h3
private lemma yr {α : Type} {r : α → α → Prop} (hs : ∀ x y, r x y → r y x)
 {a b : α} (h : Am r a b) :Am r b a:=by
 induction h with
 | refl=>exact D5
 | tail _ hxy ih=>exact Relation.ReflTransGen.head (hs _ _ hxy) ih
private def jL {α β : Type} (cyc : α → Ls β) (tag : β → α) (pos : β → ℕ)
 (ju : ∀ b : β, pos b < (cyc (tag b)).length)
 (jR : ∀ b : β, (cyc (tag b))[pos b]'(ju b) = b)
 (htag : ∀ (a : α) (i : ℕ) (hi : i < (cyc a).length), tag ((cyc a)[i]'hi) = a)
 (hnodup : ∀ a : α, (cyc a).Nodup) :ep β where
 toFun b:=let L:=cyc (tag b)
  have z9:0<L.length:=Ei (A2 _) (ju b)
  L[(pos b+1)%L.length]'(An _ z9)
 invFun b:=let L:=cyc (tag b)
  have z9:0<L.length:=Ei (A2 _) (ju b)
  L[(pos b+L.length-1)%L.length]'(An _ z9)
 left_inv b:=by
  have hb:pos b<(cyc (tag b)).length:=ju b;have z9:0<(cyc (tag b)).length:=Ei (A2 _) hb
  set j:ℕ:=(pos b+1)%(cyc (tag b)).length;have hj:j<(cyc (tag b)).length:=An _ z9
  set b' : β :=(cyc (tag b))[j]'hj;have l:tag b'=tag b:=htag (tag b) j hj
  have o:pos b'=j:=jH cyc tag pos ju jR hnodup hj rfl l
  have Jt:(j+(cyc (tag b)).length-1)%(cyc (tag b)).length=pos b:=by
   by_cases q2:pos b+1=(cyc (tag b)).length
   · have Qs:j=0:=by
      change(pos b+1)%(cyc (tag b)).length=0;rw[q2,A3]
     rw[Qs,Ey,Ao (by omega)];omega
   · have RD:j=pos b+1:=Ao (by omega)
     rw[RD,show pos b+1+(cyc (tag b)).length-1=pos b+(cyc (tag b)).length by omega,Ap,Ao hb]
  dsimp only;exact(zS cyc l (An _ (Ei (A2 _) (ju b'))) hb (by rw[l,o,Jt])).trans (jR b)
 right_inv b:=by
  have hb:pos b<(cyc (tag b)).length:=ju b;have z9:0<(cyc (tag b)).length:=Ei (A2 _) hb
  set j:ℕ:=(pos b+(cyc (tag b)).length-1)%(cyc (tag b)).length
  have hj:j<(cyc (tag b)).length:=An _ z9;set b' : β :=(cyc (tag b))[j]'hj
  have l:tag b'=tag b:=htag (tag b) j hj;have o:pos b'=j:=jH cyc tag pos ju jR hnodup hj rfl l
  have Jt:(j+1)%(cyc (tag b)).length=pos b:=by
   by_cases h0:pos b=0
   · have Qs:j=(cyc (tag b)).length-1:=by
      change(pos b+(cyc (tag b)).length-1)%(cyc (tag b)).length=_;rw[h0,Ey,Ao (by omega)]
     rw[Qs,show(cyc (tag b)).length-1+1=(cyc (tag b)).length by omega,A3,h0]
   · have RD:j=pos b-1:=by
      change(pos b+(cyc (tag b)).length-1)%(cyc (tag b)).length=_
      rw[show pos b+(cyc (tag b)).length-1=pos b-1+(cyc (tag b)).length by omega,Ap,Ao (by omega)]
     rw[RD,show pos b-1+1=pos b by omega,Ao hb]
  dsimp only;exact(zS cyc l (An _ (Ei (A2 _) (ju b'))) hb (by rw[l,o,Jt])).trans (jR b)
private lemma yc {β : Type} (σ : ep β) (L : Ls β) (jb : ∀ (i : ℕ) (hi : i < L.length),
  σ (L[i]'hi) = L[(i + 1) % L.length]'(An _ (Ei (A2 _) hi)))
 {yw Qh : ℕ} (h₁ : yw < L.length) (h₂ : Qh < L.length) :
 Equiv.Perm.SameCycle σ (L[yw]'h₁) (L[Qh]'h₂):=by
 have z9:0<L.length:=Ei (A2 _) h₁
 have l:∀ k:ℕ,(σ ^ k) (L[yw]'h₁)=L[(yw+k)%L.length]'(An _ z9):=by
  intro k
  induction k with
  | zero=>simp[Nat.mod_eq_of_lt h₁]
  | succ k ih=>
   rw[pow_succ',Equiv.Perm.mul_apply,ih,jb];congr 1;rw[Eo,Ee]
 refine⟨((Qh+L.length-yw):ℕ),?_⟩;rw[H0,l];congr 1
 rw[show yw+(Qh+L.length-yw)=Qh+L.length by omega,Ap,Ao h₂]
private lemma y0 {α β : Type} (cyc : α → Ls β) (tag : β → α) (pos : β → ℕ)
 (ju : ∀ b : β, pos b < (cyc (tag b)).length)
 (jR : ∀ b : β, (cyc (tag b))[pos b]'(ju b) = b)
 (htag : ∀ (a : α) (i : ℕ) (hi : i < (cyc a).length), tag ((cyc a)[i]'hi) = a)
 (hnodup : ∀ a : α, (cyc a).Nodup)
 (a : α) (i : ℕ) (hi : i < (cyc a).length) :
 jL cyc tag pos ju jR htag hnodup ((cyc a)[i]'hi)=
  (cyc a)[(i+1)%(cyc a).length]'(An _ (Ei (A2 _) hi)):=by
 set b : β :=(cyc a)[i]'hi;have l:tag b=a:=htag a i hi
 have o:pos b=i:=jH cyc tag pos ju jR hnodup hi rfl l
 exact zS cyc l (An _ (Ei (A2 _) (ju b))) (An _ (Ei (A2 _) hi)) (by rw[l,o])
private lemma qC {α β : Type} [Fintype β] [DecidableEq α]
 [DecidableEq β] (cyc : α → Ls β) (tag : β → α) (pos : β → ℕ)
 (ju : ∀ b : β, pos b < (cyc (tag b)).length)
 (jR : ∀ b : β, (cyc (tag b))[pos b]'(ju b) = b)
 (htag : ∀ (a : α) (i : ℕ) (hi : i < (cyc a).length), tag ((cyc a)[i]'hi) = a) (a : α) :
 Finset.univ.filter (fun b : β =>tag b=a)=(cyc a).toFinset:=by
 ext b;simp only[Ax,Ay,true_and,List.mem_toFinset];constructor
 · intro h
   have hm:b∈cyc (tag b):=by
    have h0:(cyc (tag b))[pos b]'(ju b)∈cyc (tag b):=List.getElem_mem (ju b)
    exact Eq.subst (motive:=fun x=>x∈cyc (tag b)) (jR b) h0
   rwa[h] at hm
 · intro hm;obtain⟨i,hi,l⟩:=List.getElem_of_mem hm;rw[←l];exact htag a i hi
private structure zc where
 V:ℕ
 E:ℕ
 F:ℕ
 faces_pos:0<F
 euler:V+F=E+1
 src:Fn E×Bool->Fn V
 lf:Fn E×Bool->Op (Fn F)
 qF0:Op (Fn F)->Ls (Fn E×Bool)
 qP0:Fn E×Bool->ℕ
 hfpos:∀ d,qP0 d<(qF0 (lf d)).length
 hfget:∀ d,(qF0 (lf d))[qP0 d]'(hfpos d)=d
 hftag:∀ o i (hi:i<(qF0 o).length),lf ((qF0 o)[i]'hi)=o
 qfd:∀ o,(qF0 o).Nodup
 qfn:∀ o,0<(qF0 o).length
 qfc :
  ∀ o i (hi:i<(qF0 o).length),src (dartRev E ((qF0 o)[i]'hi))=
    src ((qF0 o)[(i+1)%(qF0 o).length]'(An _ (qfn o)))
 qV0:Fn V->Ls (Fn E×Bool)
 qQ0:Fn E×Bool->ℕ
 hvpos:∀ d,qQ0 d<(qV0 (src d)).length
 hvget:∀ d,(qV0 (src d))[qQ0 d]'(hvpos d)=d
 hvtag:∀ v i (hi:i<(qV0 v).length),src ((qV0 v)[i]'hi)=v
 qvd:∀ v,(qV0 v).Nodup
 qvn:∀ v,0<(qV0 v).length
 qvr :
  ∀ v i (hi:i<(qV0 v).length),let Jo:=(qV0 v)[(i+1)%(qV0 v).length]'(An _ (qvn v))
   let l:=dartRev E Jo
   (qF0 (lf l))[(qP0 l+1)%(qF0 (lf l)).length]'(An _ (qfn (lf l)))=(qV0 v)[i]'hi
 conn :
  ∀ u v:Fn V,Am
    (fun a b=>∃ d:Fn E×Bool,src d=a∧src (dartRev E d)=b) u v
private abbrev zc.qtd (S : zc) :Ah:=
 let fn:ep (Fn S.E×Bool):=jL S.qF0 S.lf S.qP0 S.hfpos S.hfget S.hftag S.qfd
 let rot:ep (Fn S.E×Bool):=fn.symm.trans (dartRev S.E)
 have l:(dartRev S.E).trans rot.symm=fn:=by
  apply Equiv.ext;intro d
  simp only[rot,Equiv.symm_trans_apply,Equiv.symm_symm,Equiv.trans_apply,Jg,zT]
 have q:∀ d,S.src (dartRev S.E d)=S.src (fn d):=by
  intro d;have hc:=S.qfc (S.lf d) (S.qP0 d) (S.hfpos d);rw[S.hfget d] at hc;exact hc
 {
  numVertices:=S.V
  numEdges:=S.E,numFaces:=S.F,src:=S.src,rot:=rot,leftFace:=S.lf,faces_pos:=S.faces_pos
  rot_src:=fun d=>by
   simp only[rot,Equiv.trans_apply];rw[q (fn.symm d),Af]
  rot_sameCycle:=fun d₁ d₂ hsrc=>by
   have jb:∀(v:Fn S.V) (i:ℕ) (hi:i<(S.qV0 v).length),rot ((S.qV0 v)[i]'hi)=
     (S.qV0 v)[(i+1)%(S.qV0 v).length]'(An _ (S.qvn v)):=by
    intro v i hi;set dn:=(S.qV0 v)[(i+1)%(S.qV0 v).length]'(An _ (S.qvn v))
    have h1:fn (dartRev S.E dn)=(S.qV0 v)[i]'hi:=S.qvr v i hi
    have h2:fn.symm ((S.qV0 v)[i]'hi)=dartRev S.E dn:=(Equiv.symm_apply_eq fn).mpr h1.symm
    simp only[rot,Equiv.trans_apply,h2,zT]
   set v:=S.src d₁;have Qa:S.qQ0 d₁<(S.qV0 v).length:=S.hvpos d₁
   have y8:S.qQ0 d₂<(S.qV0 v).length:=hsrc▸S.hvpos d₂;have JM:(S.qV0 v)[S.qQ0 d₁]'Qa=d₁:=S.hvget d₁
   have JI:(S.qV0 v)[S.qQ0 d₂]'y8=d₂:=(zS S.qV0 hsrc y8 (S.hvpos d₂) rfl).trans (S.hvget d₂)
   rw[←JM,←JI];exact yc rot (S.qV0 v) (jb v) Qa y8
  src_surj:=fun v=>⟨(S.qV0 v)[0]'(S.qvn v),S.hvtag v 0 (S.qvn v)⟩
  leftFace_faceNext:=fun d=>by
   rw[l];exact S.hftag (S.lf d) ((S.qP0 d+1)%(S.qF0 (S.lf d)).length) (An _ (S.qfn (S.lf d)))
  leftFace_sameCycle:=fun d₁ d₂ ji=>by
   rw[l];set o:=S.lf d₁;have Qa:S.qP0 d₁<(S.qF0 o).length:=S.hfpos d₁
   have y8:S.qP0 d₂<(S.qF0 o).length:=ji▸S.hfpos d₂;have JM:(S.qF0 o)[S.qP0 d₁]'Qa=d₁:=S.hfget d₁
   have JI:(S.qF0 o)[S.qP0 d₂]'y8=d₂:=(zS S.qF0 ji y8 (S.hfpos d₂) rfl).trans (S.hfget d₂)
   rw[←JM,←JI];exact yc fn (S.qF0 o) (y0 S.qF0 S.lf S.qP0 S.hfpos S.hfget S.hftag S.qfd o) Qa y8
  face_surj:=fun f=>⟨(S.qF0 (some f))[0]'(S.qfn (some f)),S.hftag (some f) 0 (S.qfn (some f))⟩
  outer_nonempty:=⟨(S.qF0 none)[0]'(S.qfn none),S.hftag none 0 (S.qfn none)⟩,connected:=S.conn
  euler_disk:=S.euler}
private lemma zc.qfn1 (S : zc) (d : Fn S.E × Bool) : (zc.qtd S).faceNext d=
  (S.qF0 (S.lf d))[(S.qP0 d+1)%(S.qF0 (S.lf d)).length]'(An _ (S.qfn (S.lf d))):=by
 let fn:=jL S.qF0 S.lf S.qP0 S.hfpos S.hfget S.hftag S.qfd
 have h:((dartRev S.E).trans (fn.symm.trans (dartRev S.E)).symm) d=fn d:=by
  rw[Equiv.trans_apply,Equiv.symm_trans_apply,Equiv.symm_symm,Jg,zT]
 exact h
private lemma zc.toDisk_rot_getElem (S : zc) (v : Fn S.V) (i : ℕ) (hi : i < (S.qV0 v).length) :
 (zc.qtd S).rot ((S.qV0 v)[i]'hi)=(S.qV0 v)[(i+1)%(S.qV0 v).length]'(An _ (S.qvn v)):=by
 let fn:ep (Fn S.E×Bool):=jL S.qF0 S.lf S.qP0 S.hfpos S.hfget S.hftag S.qfd
 set dn:=(S.qV0 v)[(i+1)%(S.qV0 v).length]'(An _ (S.qvn v))
 have h1:fn (dartRev S.E dn)=(S.qV0 v)[i]'hi:=S.qvr v i hi
 have h2:fn.symm ((S.qV0 v)[i]'hi)=dartRev S.E dn:=(Equiv.symm_apply_eq fn).mpr h1.symm
 change dartRev S.E (fn.symm ((S.qV0 v)[i]'hi))=dn;rw[h2,zT]
private lemma zc.qvd1 (S : zc) (v : Fn S.V) : (zc.qtd S).vertexDegree v= (S.qV0 v).length:=
 by
 change(Finset.univ.filter (fun d=>S.src d=v)).card=_
 rw[qC S.qV0 S.src S.qQ0 S.hvpos S.hvget S.hvtag v,List.toFinset_card_of_nodup (S.qvd v)]
private lemma zc.qfd1 (S : zc) (f : Fn S.F) : (zc.qtd S).faceDegree f= (S.qF0 (some f)).length:=
 by
 change(Finset.univ.filter (fun d=>S.lf d=some f)).card=_
 rw[qC S.qF0 S.lf S.qP0 S.hfpos S.hfget S.hftag (some f),
  List.toFinset_card_of_nodup (S.qfd (some f))]
private lemma zc.qfs1 (S : zc) (f : Fn S.F) (w : Fn S.E → ℕ) :
 ∑ d∈Finset.univ.filter (fun d:Fn S.E×Bool=>S.lf d=some f),w d.1=
  ((S.qF0 (some f)).map (fun d=>w d.1)).sum:=
 by
 rw[qC S.qF0 S.lf S.qP0 S.hfpos S.hfget S.hftag (some f),
  List.sum_toFinset (fun d=>w d.1) (S.qfd (some f))]
private lemma zc.qfi1 (S : zc) (o : Op (Fn S.F))
 (Zy : ((S.qF0 o).map S.src).Nodup) {d₁ d₂ : Fn S.E × Bool}
 (h₁ : (zc.qtd S).leftFace d₁ = o) (h₂ : (zc.qtd S).leftFace d₂ = o)
 (hs : (zc.qtd S).src d₁ = (zc.qtd S).src d₂) :d₁=d₂:=by
 change S.lf d₁=o at h₁;change S.lf d₂=o at h₂;have Qa:S.qP0 d₁<(S.qF0 o).length:=h₁▸S.hfpos d₁
 have y8:S.qP0 d₂<(S.qF0 o).length:=h₂▸S.hfpos d₂
 have JM:(S.qF0 o)[S.qP0 d₁]'Qa=d₁:=(zS S.qF0 h₁.symm Qa (S.hfpos d₁) rfl).trans (S.hfget d₁)
 have JI:(S.qF0 o)[S.qP0 d₂]'y8=d₂:=(zS S.qF0 h₂.symm y8 (S.hfpos d₂) rfl).trans (S.hfget d₂)
 have GJ:S.qP0 d₁<((S.qF0 o).map S.src).length:=by simpa using Qa
 have Gr:S.qP0 d₂<((S.qF0 o).map S.src).length:=by simpa using y8
 have qr:((S.qF0 o).map S.src)[S.qP0 d₁]'GJ=((S.qF0 o).map S.src)[S.qP0 d₂]'Gr:=by
  simp only[E3,JM,JI];exact hs
 have Jt:S.qP0 d₁=S.qP0 d₂:=(List.Nodup.getElem_inj_iff Zy).mp qr;rw[←JM,←JI];simp only[Jt]
private lemma zc.qnp1 (S : zc)
 (Zy : ∀ v : Fn S.V, ((S.qV0 v).map (fun d => S.src (dartRev S.E d))).Nodup)
 {d₁ d₂ : Fn S.E × Bool}
 (hs : (zc.qtd S).src d₁ = (zc.qtd S).src d₂)
 (hd : (zc.qtd S).dst d₁ = (zc.qtd S).dst d₂) :d₁=d₂:=by
 change S.src d₁=S.src d₂ at hs;have Qa:S.qQ0 d₁<(S.qV0 (S.src d₁)).length:=S.hvpos d₁
 have y8:S.qQ0 d₂<(S.qV0 (S.src d₁)).length:=hs▸S.hvpos d₂
 have JM:(S.qV0 (S.src d₁))[S.qQ0 d₁]'Qa=d₁:=S.hvget d₁
 have JI:(S.qV0 (S.src d₁))[S.qQ0 d₂]'y8=d₂:=(zS S.qV0 hs y8 (S.hvpos d₂) rfl).trans (S.hvget d₂)
 let g:Fn S.E×Bool->Fn S.V:=fun d=>S.src (dartRev S.E d)
 have GJ:S.qQ0 d₁<((S.qV0 (S.src d₁)).map g).length:=by simpa using Qa
 have Gr:S.qQ0 d₂<((S.qV0 (S.src d₁)).map g).length:=by simpa using y8
 have qr:((S.qV0 (S.src d₁)).map g)[S.qQ0 d₁]'GJ=((S.qV0 (S.src d₁)).map g)[S.qQ0 d₂]'Gr:=by
  simp only[E3,JM,JI];exact hd
 have Jt:S.qQ0 d₁=S.qQ0 d₂:=(List.Nodup.getElem_inj_iff (Zy (S.src d₁))).mp qr
 rw[←JM,←JI];simp only[Jt]
private lemma z1 (K : Ah) {u v : Fn K.numVertices} (h : K.Adj u v) : K.Adj v u:=by
 rcases h with⟨d,hs,hd⟩
 refine⟨dartRev K.numEdges d,hd,?_⟩;change K.src (dartRev K.numEdges _)=u;rwa[zT]
private def q1 (K : Ah) (a b u v : Fn K.numVertices) :Prop:=
 Am (fun x y=>x≠a∧x≠b∧y≠a∧y≠b∧K.Adj x y) u v
private lemma ya {K : Ah} {a b u v : Fn K.numVertices} (h : q1 K a b u v) :q1 K a b v u:=
 yr (fun _ _ ⟨h1,h2,h3,h4,Jh⟩=>⟨h3,h4,h1,h2,z1 K Jh⟩) h
private lemma z7 {K : Ah} {a b u v : Fn K.numVertices}
 (d8 : u ≠ a) (gl : u ≠ b) (RY : v ≠ a) (l : v ≠ b) (Jh : K.Adj u v) :
 q1 K a b u v:=
 D6 ⟨d8,gl,RY,l,Jh⟩
private def zx (K : Ah) :Ls (Fn K.numVertices)->Prop
 | []=>True| [_]=>True| x ::y ::rest=>K.Adj x y∧zx K (y ::rest)
private lemma qQ {K : Ah} {a b : Fn K.numVertices} :
 ∀{p:Ls (Fn K.numVertices)} {u v:Fn K.numVertices},p.head? =some u->p.getLast? =some v->zx K p->
  (∀ x∈p,x≠a∧x≠b)->q1 K a b u v
 | [],_,_,hh,_,_,_=>by cases hh
 | [x],u,v,hh,hl,_,_=>by
  cases Au hh;cases Au hl;exact D5
 | x ::y ::rest,u,v,hh,hl,⟨Jh,hrest⟩,havoid=>by
  cases Au hh
  have hx:=havoid x (by simp);have hy:=havoid y (by simp)
  exact D7 (z7 hx.1 hx.2 hy.1 hy.2 Jh)
    (qQ (p:=y ::rest) rfl hl hrest
     (fun z hz=>havoid z (List.mem_cons_of_mem x hz)))
private lemma zz {α : Type} (a b : α) (jT t₁ t₂ : Ls α) (h₀₁ : ∀ x, x ∈ jT → x ∈ t₁ → False)
 (h₁₂ : ∀ x, x ∈ t₁ → x ∈ t₂ → False)
 (C : ∀ x, x ∈ jT → x ∈ t₂ → False) :
 (∀ x∈jT,x≠a∧x≠b)∨(∀ x∈t₁,x≠a∧x≠b)∨(∀ x∈t₂,x≠a∧x≠b):=by
 by_cases h0:∀ x∈jT,x≠a∧x≠b
 · exact El h0
 · by_cases h1:∀ x∈t₁,x≠a∧x≠b
   · exact Em (El h1)
   · right;right;intro x hx
     have I:a∈jT∨b∈jT:=by
      by_contra hno;apply h0
      intro z hz;exact⟨fun l=>hno (El (l▸hz)),fun o=>hno (Em (o▸hz))⟩
     have B:a∈t₁∨b∈t₁:=by
      by_contra hno;apply h1
      intro z hz;exact⟨fun l=>hno (El (l▸hz)),fun o=>hno (Em (o▸hz))⟩
     rcases I with q|r
     · have G:a∉t₁:=fun WX=>h₀₁ a q WX;have RA:b∈t₁:=B.resolve_left G
       exact⟨fun Sm=>C a q (Sm▸hx),fun hxb=>h₁₂ b RA (hxb▸hx)⟩
     · have H:b∉t₁:=fun RA=>h₀₁ b r RA;have WX:a∈t₁:=B.resolve_right H
       exact⟨fun Sm=>h₁₂ a WX (Sm▸hx),fun hxb=>C b r (hxb▸hx)⟩
private lemma q6 (K : Ah) (h4 : 4 ≤ K.numVertices) (R : Fn K.numVertices → Prop)
 (o : ∀ a b : Fn K.numVertices, ∃ r, R r ∧ r ≠ a ∧ r ≠ b)
 (l : ∀ a b ys yt : Fn K.numVertices,
  R ys → R yt → ys ≠ a → ys ≠ b → yt ≠ a → yt ≠ b → q1 K a b ys yt)
 (B : ∀ u : Fn K.numVertices, ¬ R u →
  ∃ (jT t₁ t₂ : Ls (Fn K.numVertices)) (jy e₁ e₂ : Fn K.numVertices),
   jT.getLast? = some jy ∧ t₁.getLast? = some e₁ ∧ t₂.getLast? = some e₂ ∧
   R jy ∧ R e₁ ∧ R e₂ ∧
   zx K (u :: jT) ∧ zx K (u :: t₁) ∧ zx K (u :: t₂) ∧
   (∀ x, x ∈ jT → x ∈ t₁ → False) ∧
   (∀ x, x ∈ t₁ → x ∈ t₂ → False) ∧
   (∀ x, x ∈ jT → x ∈ t₂ → False)) :
 K.IsVertexThreeConnected:=by
 refine⟨h4,fun a b u v Uv hub hva Vo=> ?_⟩;obtain⟨J5,ZE,C,G⟩:=o a b
 have J:∀ w:Fn K.numVertices,w≠a->w≠b->q1 K a b w J5:=by
  intro w hwa hwb
  by_cases O:R w
  · exact l a b w J5 O ZE hwa hwb C G
  · obtain⟨jT,t₁,t₂,jy,e₁,e₂,XO,XV,U,T,Q,S,UC,WW,UU,X,P,Y⟩:=B w O
    have H:∀(t:Ls (Fn K.numVertices)) (e:Fn K.numVertices),
     t.getLast? =some e->(w ::t).getLast? =some e∧e∈t:=by
     intro t e hl
     cases t with
     | nil=>cases hl
     | cons z zs=>
      refine⟨hl,?_⟩;have Qm:e∈(z ::zs).getLast? :=hl▸Option.mem_def.mpr rfl
      exact List.mem_of_mem_getLast? Qm
    have I:∀ t:Ls (Fn K.numVertices),(∀ x∈t,x≠a∧x≠b)->∀ x∈w ::t,x≠a∧x≠b:=by
     intro t ht x hx;rcases List.mem_cons.mp hx with rfl|hxt
     · exact⟨hwa,hwb⟩
     · exact ht x hxt
    rcases zz a b jT t₁ t₂ X P Y with h0|h1|h2
    · obtain⟨hl,q⟩:=H jT jy XO
      exact D7 (qQ rfl hl UC (I jT h0)) (l a b jy J5 T ZE (h0 jy q).1 (h0 jy q).2 C G)
    · obtain⟨hl,q⟩:=H t₁ e₁ XV
      exact D7 (qQ rfl hl WW (I t₁ h1)) (l a b e₁ J5 Q ZE (h1 e₁ q).1 (h1 e₁ q).2 C G)
    · obtain⟨hl,q⟩:=H t₂ e₂ U
      exact D7 (qQ rfl hl UU (I t₂ h2)) (l a b e₂ J5 S ZE (h2 e₂ q).1 (h2 e₂ q).2 C G)
 exact D7 (J u Uv hub) (ya (J v hva Vo))
private lemma zW {n L : ℕ} (hL : 0 < L) (w : ZM L → FL n) (c : FL n) (Jx : ZM L) (k : ℕ)
 (hrun : ∀ t < k, w (Jx + (t : ZM L)) = c)
 (huniq : ∀ j : ZM L, (∀ t < k, w (j + (t : ZM L)) = c) → j = Jx) :
 IsPrimitiveWord w:=by
 refine⟨hL,fun p Je=> ?_⟩
 have Xm:∀ t<k,w ((Jx+p)+(t:ZM L))=c:=by
  intro t ht
  rw[show Jx+p+(t:ZM L)=(Jx+(t:ZM L))+p by
   rw[Ee,add_comm p,←Ee],Je,hrun t ht]
 have qr:Jx+p=Jx:=huniq (Jx+p) Xm;have h1:=cA (fun x=> -Jx+x) qr;simpa[←add_assoc] using h1
private lemma zY {n L : ℕ} {w : ZM L → FL n} (jE : IsPrimitiveWord w) {i j : ZM L} (jo : i ≠ j) :
 ¬SameRelatorOrbit w i j:=by
 rintro⟨p,Je,qr⟩;rw[jE.2 p Je,Ex] at qr;exact jo qr
private def zv {N : ℕ} (len : Fn N → ℕ) (i : ℕ) :ℕ:= ∑ e∈Finset.univ.filter (fun e:Fn N=>e.1< i),
 len e
private lemma QM {N : ℕ} (len : Fn N → ℕ) :zv len 0=0:=by simp[zv]
private lemma jB {N : ℕ} (len : Fn N → ℕ) (e : Fn N) : zv len (e.1+1)=zv len e.1+len e:=by
 have VS:Finset.univ.filter (fun x:Fn N=>x.1<e.1+1)=
  insert e (Finset.univ.filter (fun x:Fn N=>x.1<e.1)):=by
  ext x;simp only[Ax,Ay,true_and,Be];constructor
  · intro hx
    by_cases l:x.1=e.1
    · exact El (fx l)
    · exact Em (by omega)
  · rintro(rfl|hx)<;>omega
 have o:e∉Finset.univ.filter (fun x:Fn N=>x.1<e.1):=by simp
 simp only[zv,VS,Finset.sum_insert o,add_comm (len e)]
private lemma j9 {N : ℕ} (len : Fn N → ℕ) {i j : ℕ} (hij : i ≤ j) : zv len i≤zv len j:=
 Finset.sum_le_sum_of_subset (fun _ hx=>by
  simp only[Ax,Ay,true_and] at hx ⊢;omega)
private lemma yF {N : ℕ} (len : Fn N → ℕ) : zv len N=∑ e:Fn N,len e:=by
 have VS:Finset.univ.filter (fun e:Fn N=>e.1<N)=Finset.univ:=by ext e;simp
 simp only[zv,VS]
private lemma yI {N : ℕ} (len : Fn N → ℕ) (e : Fn N) {t : ℕ} (ht : t < len e) :
 zv len e.1+t<∑ x:Fn N,len x:=by
 have h1:zv len e.1+t<zv len (e.1+1):=by rw[jB];omega
 exact Bt h1 (yF len▸j9 len (Dv e.2))
private lemma jk {N : ℕ} (len : Fn N → ℕ)
 {e₁ e₂ : Fn N} {t₁ t₂ : ℕ} (h₁ : t₁ < len e₁) (h₂ : t₂ < len e₂)
 (qr : zv len e₁.1 + t₁ = zv len e₂.1 + t₂) :
 e₁=e₂∧t₁=t₂:=by
 rcases lt_trichotomy e₁.1 e₂.1 with jW|l|hgt
 · have KN:zv len (e₁.1+1)≤zv len e₂.1:=j9 len jW;rw[jB] at KN;omega
 · have he:e₁=e₂:=fx l;subst he;exact⟨rfl,by omega⟩
 · have KN:zv len (e₂.1+1)≤zv len e₁.1:=j9 len hgt;rw[jB] at KN;omega
private lemma jA {N : ℕ} (len : Fn N → ℕ) (QN : ℕ) (Jt : QN < ∑ e : Fn N, len e) :
 ∃(e:Fn N) (t:ℕ),t<len e∧zv len e.1+t=QN:=by
 rw[←yF len] at Jt
 have GY:∀ k:ℕ,k≤N->QN<zv len k->∃(e:Fn N) (t:ℕ),t<len e∧zv len e.1+t=QN:=by
  intro k
  induction k with
  | zero=>intro _ h;rw[QM] at h;omega
  | succ k ih=>
   intro hk jW;let l:Fn N:=⟨k,hk⟩;have f9:zv len (k+1)=zv len k+len l:=jB len l
   by_cases Xl:QN<zv len k
   · exact ih (Nat.le_of_succ_le hk) Xl
   · have Va:zv len k≤QN:=Nat.not_lt.mp Xl;have o:QN-zv len k<len l:=by omega
     exact⟨l,QN-zv len k,o,Nat.add_sub_of_le Va⟩
 exact GY N (Ej N) Jt
private noncomputable def buildEdgeSubdivision (K : Ah)
 (len : Fn K.numEdges → ℕ) (z9 : ∀ e, 0 < len e) :
 Σ E:Ah,{S:IsEdgeSubdivision K E//S.subLen=len}:=by
 let G:Fn K.numEdges->ℕ:=fun e=>len e-1;let E':ℕ:=∑ e:Fn K.numEdges,len e
 let V':ℕ:=K.numVertices+∑ e:Fn K.numEdges,G e
 have GU:E'=(∑ e:Fn K.numEdges,G e)+K.numEdges:=by
  have h1:E'=∑ e:Fn K.numEdges,(G e+1):=Bf rfl (fun e _=>by dsimp only[G];have:=z9 e;omega)
  rw[h1,En,Finset.sum_const,Finset.card_fin,smul_eq_mul,mul_one]
 have Kf:V'+K.numFaces=E'+1:=by
  have he:=K.euler_disk;change K.numVertices+(∑ e,G e)+K.numFaces=E'+1;omega
 let l:(e:Fn K.numEdges)->(t:ℕ)->t<len e->Fn E':=fun e t ht=>⟨zv len e.1+t,yI len e ht⟩
 let o:Fn E'->Fn K.numEdges:=fun e'=>D9 (jA len e'.1 e'.2)
 let B:Fn E'->ℕ:=fun e'=>D9 (Ep (jA len e'.1 e'.2))
 have Q:∀ e':Fn E',B e'<len (o e')∧zv len (o e').1+B e'=e'.1:=fun e'=>Ep (Ep (jA len e'.1 e'.2))
 have qz:∀ e':Fn E',l (o e') (B e') (Q e').1=e':=fun e'=>fx (Q e').2
 have U:∀(e:Fn K.numEdges) (t:ℕ) (ht:t<len e),o (l e t ht)=e∧B (l e t ht)=t:=by
  intro e t ht;exact jk len (Q (l e t ht)).1 ht (Q (l e t ht)).2
 let P:Fn K.numVertices↪Fn V':=⟨fun v=>⟨v.1,Bt v.2 (Nat.le_add_right _ _)⟩,
   fun _ _ h=>fx (Fin.mk.inj h)⟩
 let Zt:(e:Fn K.numEdges)->(s:ℕ)->s<G e->Fn V':=fun e s hs=>⟨K.numVertices+(zv G e.1+s),
    Nat.add_lt_add_left (yI G e hs) K.numVertices⟩
 have Qy:∀ v e s (hs:s<G e),P v≠Zt e s hs:=by
  intro v e s hs h;have hv:=Fin.mk.inj h;exact Ez hv (by have:=v.2;omega)
 have ZK:∀ e₁ jf (h₁:jf<G e₁) e₂ je (h₂:je<G e₂),Zt e₁ jf h₁=Zt e₂ je h₂->e₁=e₂∧jf=je:=by
  intro e₁ jf h₁ e₂ je h₂ h;have hv:zv G e₁.1+jf=zv G e₂.1+je:=by have:=Fin.mk.inj h;omega
  exact jk G h₁ h₂ hv
 let O:(e:Fn K.numEdges)->(k:ℕ)->k≤len e->Fn V':=fun e k hk=>if WG:k=0 then P (K.src (e,false))
   else if hkl:k=len e then P (K.dst (e,false))
   else Zt e (k-1) (by dsimp only[G];omega)
 let I:Fn E'×Bool->Fn V':=fun d=>let e:=o d.1
  let t:=B d.1;have ht:t<len e:=(Q d.1).1
  if d.2 then O e (t+1) (Dv ht)
  else O e t (Bu ht)
 have X:∀(e:Fn K.numEdges) (t:ℕ) (ht:t<len e) (b:Bool),I (l e t ht,b)=if b then O e (t+1) (Dv ht)
   else O e t (Bu ht):=by
  intro e t ht b
  have ZF:∀{e₁ e₂:Fn K.numEdges} (he:e₁=e₂) {y2 Ja:ℕ} (hk:y2=Ja)
   (h₁:y2≤len e₁) (h₂:Ja≤len e₂),O e₁ y2 h₁=O e₂ Ja h₂:=by
   intro e₁ e₂ he y2 Ja hk _ _;subst he;subst hk;rfl
  obtain⟨he,q⟩:=U e t ht
  cases b
  · exact ZF he q (Bu (Q _).1) (Bu ht)
  · exact ZF he (cA (· +1) q) (Dv (Q _).1) (Dv ht)
 let RR:Fn E'×Bool->Op (Fn K.numFaces):=fun d=>K.leftFace (o d.1,d.2)
 have yA:∀ e t (ht:t<len e) b,RR (l e t ht,b)=K.leftFace (e,b):=by
  intro e t ht b;simp only[RR,(U e t ht).1]
 let C:Fn K.numEdges×Bool->Fn E'×Bool:=fun d=>if d.2 then(l d.1 (len d.1-1) (Cf (z9 d.1) Er),true)
  else(l d.1 0 (z9 d.1),false)
 let T:Fn K.numEdges×Bool->Fn E'×Bool:=fun d=>if d.2 then(l d.1 0 (z9 d.1),true)
  else(l d.1 (len d.1-1) (Cf (z9 d.1) Er),false)
 let H:Fn E'×Bool->Fn E'×Bool:=fun d=>let e:=o d.1
  let t:=B d.1;have ht:t<len e:=(Q d.1).1
  if d.2 then if QD:t=0 then C (K.faceNext (e,true))
   else(l e (t-1) (by omega),true)
  else if J1:t+1<len e then(l e (t+1) J1,false)
   else C (K.faceNext (e,false))
 let Z:Fn E'×Bool->Fn E'×Bool:=fun d=>let e:=o d.1
  let t:=B d.1;have ht:t<len e:=(Q d.1).1
  if d.2 then if J1:t+1<len e then(l e (t+1) J1,true)
   else T (K.faceNext.symm (e,true))
  else if QD:t=0 then T (K.faceNext.symm (e,false))
   else(l e (t-1) (by omega),false)
 have QP:∀ d:Fn K.numEdges×Bool,Z (C d)=T (K.faceNext.symm d):=by
  intro⟨e,b⟩
  cases b with
  | false=>
   obtain⟨he,q⟩:=U e 0 (z9 e)
   change(if h0:B (l e 0 (z9 e))=0 then T (K.faceNext.symm (o (l e 0 (z9 e)),false)) else _)=_
   rw[Ed q,he]
  | true=>
   have qk:len e-1<len e:=Cf (z9 e) Er;obtain⟨he,q⟩:=U e (len e-1) qk
   have Wg:¬(B (l e (len e-1) qk)+1<len (o (l e (len e-1) qk))):=by rw[he,q];omega
   change(if hl:B (l e (len e-1) qk)+1<len (o (l e (len e-1) qk)) then _ else
    T (K.faceNext.symm (o (l e (len e-1) qk),true)))=_
   rw[Ec Wg,he]
 have yq:∀ d:Fn K.numEdges×Bool,H (T d)=C (K.faceNext d):=by
  intro⟨e,b⟩
  cases b with
  | false=>
   have qk:len e-1<len e:=Cf (z9 e) Er;obtain⟨he,q⟩:=U e (len e-1) qk
   have Wg:¬(B (l e (len e-1) qk)+1<len (o (l e (len e-1) qk))):=by rw[he,q];omega
   change(if hl:B (l e (len e-1) qk)+1<len (o (l e (len e-1) qk)) then _ else
    C (K.faceNext (o (l e (len e-1) qk),false)))=_
   rw[Ec Wg,he]
  | true=>
   obtain⟨he,q⟩:=U e 0 (z9 e)
   change(if h0:B (l e 0 (z9 e))=0 then C (K.faceNext (o (l e 0 (z9 e)),true)) else _)=_;rw[Ed q,he]
 let J:ep (Fn E'×Bool):={
   toFun:=H
   invFun:=Z
   left_inv:=fun⟨e',b⟩=>by
    have ht:B e'<len (o e'):=(Q e').1
    cases b with
    | false=>
     by_cases J1:B e'+1<len (o e')
     · have h1:H (e',false)=(l (o e') (B e'+1) J1,false):=by
        simp only[H,Bool.false_eq_true,↓reduceIte,J1,↓reduceDIte]
       rw[h1];obtain⟨he,q⟩:=U (o e') (B e'+1) J1;have QQ:B (l (o e') (B e'+1) J1)≠0:=by rw[q];omega
       simp only[Z,Bool.false_eq_true,↓reduceIte,QQ,↓reduceDIte];refine px ?_ rfl
       refine De ?_ (qz e');apply fx;simp only[l,he,q];omega
     · have q2:B e'=len (o e')-1:=by omega
       have h1:H (e',false)=C (K.faceNext (o e',false)):=by
        simp only[H,Bool.false_eq_true,↓reduceIte,J1,↓reduceDIte]
       rw[h1,QP,Ae];dsimp only[T];simp only[Bool.false_eq_true,↓reduceIte];refine px ?_ rfl
       calc
        l (o e') (len (o e')-1) (Cf (z9 _) Er)=l (o e') (B e') ht:=by apply fx;simp only[l,q2]
        _ = e':=qz e'
    | true=>
     by_cases QD:B e'=0
     · have h1:H (e',true)=C (K.faceNext (o e',true)):=by
        simp only[H,↓reduceIte,QD,↓reduceDIte]
       rw[h1,QP,Ae];dsimp only[T];simp only[↓reduceIte];refine px ?_ rfl
       calc
        l (o e') 0 (z9 _)=l (o e') (B e') ht:=by apply fx;simp only[l,QD]
        _ = e':=qz e'
     · have qk:B e'-1<len (o e'):=by have:=(Q e').1;omega
       have h1:H (e',true)=(l (o e') (B e'-1) qk,true):=by simp only[H,↓reduceIte,QD,↓reduceDIte]
       rw[h1];obtain⟨he,q⟩:=U (o e') (B e'-1) qk
       have Ri:B (l (o e') (B e'-1) qk)+1<len (o (l (o e') (B e'-1) qk)):=by rw[he,q];omega
       simp only[Z,↓reduceIte,Ri,↓reduceDIte];refine px ?_ rfl;refine De ?_ (qz e')
       apply fx;simp only[l,he,q];omega
   right_inv:=fun⟨e',b⟩=>by
    have ht:B e'<len (o e'):=(Q e').1
    cases b with
    | false=>
     by_cases QD:B e'=0
     · have h1:Z (e',false)=T (K.faceNext.symm (o e',false)):=by
        simp only[Z,Bool.false_eq_true,↓reduceIte,QD,↓reduceDIte]
       rw[h1,yq,Af];dsimp only[C];simp only[Bool.false_eq_true,↓reduceIte];refine px ?_ rfl
       calc
        l (o e') 0 (z9 _)=l (o e') (B e') ht:=by apply fx;simp only[l,QD]
        _ = e':=qz e'
     · have qk:B e'-1<len (o e'):=by have:=(Q e').1;omega
       have h1:Z (e',false)=(l (o e') (B e'-1) qk,false):=by
        simp only[Z,Bool.false_eq_true,↓reduceIte,QD,↓reduceDIte]
       rw[h1];obtain⟨he,q⟩:=U (o e') (B e'-1) qk
       have Ri:B (l (o e') (B e'-1) qk)+1<len (o (l (o e') (B e'-1) qk)):=by rw[he,q];omega
       simp only[H,Bool.false_eq_true,↓reduceIte,Ri,↓reduceDIte];refine px ?_ rfl
       refine De ?_ (qz e');apply fx;simp only[l,he,q];omega
    | true=>
     by_cases J1:B e'+1<len (o e')
     · have h1:Z (e',true)=(l (o e') (B e'+1) J1,true):=by
        simp only[Z,↓reduceIte,J1,↓reduceDIte]
       rw[h1];obtain⟨he,q⟩:=U (o e') (B e'+1) J1;have QQ:B (l (o e') (B e'+1) J1)≠0:=by rw[q];omega
       simp only[H,↓reduceIte,QQ,↓reduceDIte];refine px ?_ rfl;refine De ?_ (qz e')
       apply fx;simp only[l,he,q];omega
     · have q2:B e'=len (o e')-1:=by omega
       have h1:Z (e',true)=T (K.faceNext.symm (o e',true)):=by
        simp only[Z,↓reduceIte,J1,↓reduceDIte]
       rw[h1,yq,Af];dsimp only[C];simp only[↓reduceIte];refine px ?_ rfl
       calc
        l (o e') (len (o e')-1) (Cf (z9 _) Er)=l (o e') (B e') ht:=by apply fx;simp only[l,q2]
        _ = e':=qz e'}
 let Y:ep (Fn E'×Bool):=J.symm.trans (dartRev E')
 have Z4:(dartRev E').trans Y.symm=J:=by
  apply Equiv.ext;intro d
  simp only[Y,Equiv.symm_trans_apply,Equiv.symm_symm,Equiv.trans_apply,Jg,zT]
 have yW:∀ d:Fn K.numEdges×Bool,I (C d)=P (K.src d):=by
  intro⟨e,b⟩
  cases b with
  | false=>
   simp only[C,Bool.false_eq_true,↓reduceIte,X,O,↓reduceDIte]
  | true=>
   have ju:0<len e:=z9 e;have qk:len e-1<len e:=Cf ju Er;have jo:len e-1+1≠0:=by omega
   have qr:len e-1+1=len e:=by omega
   change I (l e (len e-1) qk,true)=P (K.src (e,true));rw[X e (len e-1) qk true,Eb rfl]
   dsimp only[O];rw[Ec jo,Ed qr];rfl
 have ZD:∀ d:Fn K.numEdges×Bool,K.src (dartRev K.numEdges d)=K.src (K.faceNext d):=by
  intro d;have h:=K.rot_src (K.faceNext d)
  have hr:K.rot (K.faceNext d)=dartRev K.numEdges d:=Af K.rot _;rw[hr] at h;exact h
 have VE:∀ d:Fn E'×Bool,I (dartRev E' d)=I (J d):=by
  intro⟨e',b⟩
  have ht:B e'<len (o e'):=(Q e').1
  cases b with
  | false=>
   change I (e',true)=I (H (e',false))
   by_cases J1:B e'+1<len (o e')
   · simp only[H,Bool.false_eq_true,↓reduceIte,J1,↓reduceDIte,X];simp only[I,↓reduceIte]
   · have q2:B e'+1=len (o e'):=by omega
     have jo:B e'+1≠0:=by omega
     have Ys:H (e',false)=C (K.faceNext (o e',false)):=by dsimp only[H];rw[Ea Aq,Ec J1]
     rw[Ys,yW,←ZD];dsimp only[I,O];rw[Eb rfl,Ec jo,Ed q2];rfl
  | true=>
   change I (e',false)=I (H (e',true))
   by_cases QD:B e'=0
   · have Ys:H (e',true)=C (K.faceNext (o e',true)):=by
      dsimp only[H];rw[Eb rfl,Ed QD]
     rw[Ys,yW,←ZD];dsimp only[I,O];rw[Ea Aq,Ed QD];rfl
   · have Xl:B e'-1<len (o e'):=by omega
     have Ys:H (e',true)=(l (o e') (B e'-1) Xl,true):=by dsimp only[H];rw[Eb rfl,Ec QD]
     rw[Ys,X (o e') (B e'-1) Xl true,Eb rfl];dsimp only[I];rw[Ea Aq];have qk:B e'-1+1=B e':=by omega
     have:∀(y2 Ja:ℕ) (hk:y2=Ja) (h₁:y2≤len (o e'))
      (h₂:Ja≤len (o e')),
      O (o e') y2 h₁=O (o e') Ja h₂:=by
      intro _ _ hk _ _;subst hk;rfl
     exact this _ _ qk.symm (by have:=(Q e').1;omega) (by have:=(Q e').1;omega)
 have XX:∀ d:Fn K.numEdges×Bool,Y (C d)=C (K.rot d):=by
  intro d
  have Kl:K.faceNext (dartRev K.numEdges (K.rot d))=d:=by
   simp only[PlanarDiskComplex.faceNext,Equiv.trans_apply,zT,Equiv.symm_apply_apply]
  have W8:dartRev E' (T (dartRev K.numEdges (K.rot d)))=C (K.rot d):=by
   rcases hr:K.rot d with⟨e,b⟩
   cases b<;>simp[dartRev,T,C]
  have h1:J (T (dartRev K.numEdges (K.rot d)))=C d:=by change H _=_;rw[yq,Kl]
  have h2:J.symm (C d)=T (dartRev K.numEdges (K.rot d)):=(Equiv.symm_apply_eq J).mpr h1.symm
  simp only[Y,Equiv.trans_apply,h2,W8]
 have Yq:∀(e:Fn K.numEdges) (s:ℕ) (hs:s<G e),Y (l e (s+1) (by dsimp only[G] at hs;omega),false)=
    (l e s (by dsimp only[G] at hs;omega),true):=by
  intro e s hs;have X4:s<len e:=by dsimp only[G] at hs;omega
  have X7:s+1<len e:=by dsimp only[G] at hs;omega
  have h1:J (l e s X4,false)=(l e (s+1) X7,false):=by
   dsimp only[J,H];obtain⟨he,q⟩:=U e s X4
   have jW:B (l e s X4)+1<len (o (l e s X4)):=by rw[he,q];exact X7
   change H (l e s X4,false)=_;dsimp only[H];rw[Ea Aq,Ed jW];refine px (fx ?_) rfl;simp only[l,he,q]
  have h2:J.symm (l e (s+1) X7,false)=(l e s X4,false):=(Equiv.symm_apply_eq J).mpr h1.symm
  simp only[Y,Equiv.trans_apply,h2];rfl
 have YV:∀(e:Fn K.numEdges) (s:ℕ) (hs:s<G e),Y (l e s (by dsimp only[G] at hs;omega),true)=
    (l e (s+1) (by dsimp only[G] at hs;omega),false):=by
  intro e s hs;have X4:s<len e:=by dsimp only[G] at hs;omega
  have X7:s+1<len e:=by dsimp only[G] at hs;omega
  have h1:J (l e (s+1) X7,true)=(l e s X4,true):=by
   dsimp only[J,H];obtain⟨he,q⟩:=U e (s+1) X7;have jo:B (l e (s+1) X7)≠0:=by rw[q];omega
   change H (l e (s+1) X7,true)=_;dsimp only[H];rw[Eb rfl,Ec jo];refine px (fx ?_) rfl
   simp only[l,he,q,Nat.add_sub_cancel]
  have h2:J.symm (l e s X4,true)=(l e (s+1) X7,true):=(Equiv.symm_apply_eq J).mpr h1.symm
  simp only[Y,Equiv.trans_apply,h2];rfl
 have j8:∀ d':Fn E'×Bool,(∃ d:Fn K.numEdges×Bool,d'=C d∧I d'=P (K.src d))∨
  (∃(e:Fn K.numEdges) (s:ℕ) (hs:s<G e),I d'=Zt e s hs∧
    (d'=(l e (s+1) (by dsimp only[G] at hs;omega),false)∨
       d'=(l e s (by dsimp only[G] at hs;omega),true))):=by
  intro⟨e',b⟩
  set e:=o e';set t:=B e';have ht:t<len e:=(Q e').1;have Uj:l e t ht=e':=qz e'
  cases b with
  | false=>
   by_cases QD:t=0
   · left;refine⟨(e,false),?_,?_⟩
     · dsimp only[C];simp only[Bool.false_eq_true,↓reduceIte];refine px (De ?_ Uj).symm rfl
       apply fx;simp only[l,QD]
     · rw[←Uj,X e t ht false,Ea Aq];dsimp only[O];rw[Ed QD]
   · right;have hs:t-1<G e:=by dsimp only[G];omega
     have jo:t≠len e:=Ch ht;refine⟨e,t-1,hs,?_,El ?_⟩
     · rw[←Uj,X e t ht false,Ea Aq];dsimp only[O];rw[Ec QD,Ec jo]
     · refine px (De ?_ Uj).symm rfl;apply fx;simp only[l];omega
  | true=>
   by_cases J1:t+1=len e
   · left;refine⟨(e,true),?_,?_⟩
     · dsimp only[C];simp only[↓reduceIte];refine px (De ?_ Uj).symm rfl;apply fx;simp only[l];omega
     · have jo:t+1≠0:=by omega
       rw[←Uj,X e t ht true,Eb rfl];dsimp only[O];rw[Ec jo,Ed J1];rfl
   · right;have hs:t<G e:=by dsimp only[G];omega
     have QQ:t+1≠0:=by omega
     refine⟨e,t,hs,?_,Em ?_⟩
     · rw[←Uj,X e t ht true,Eb rfl];dsimp only[O];rw[Ec QQ,Ec J1];rfl
     · exact px Uj.symm rfl
 have yS:∀ d':Fn E'×Bool,Equiv.Perm.SameCycle J (C (o d'.1,d'.2)) d'∧
  Equiv.Perm.SameCycle J d' (T (o d'.1,d'.2)):=by
  intro⟨e',b⟩
  set e:=o e';set t:=B e';have ht:t<len e:=(Q e').1;have Uj:l e t ht=e':=qz e'
  have WS:∀(k:ℕ) (hk:k<len e),Equiv.Perm.SameCycle J (l e 0 (z9 e),false) (l e k hk,false):=by
   intro k
   induction k with
   | zero=>intro _;exact Equiv.Perm.SameCycle.refl _ _
   | succ k ih=>
    intro hk;have WG:k<len e:=Nat.lt_of_succ_lt hk;refine Equiv.Perm.SameCycle.trans (ih WG) ⟨1,?_⟩
    rw[zpow_one];change H (l e k WG,false)=_;obtain⟨he,q⟩:=U e k WG
    have jW:B (l e k WG)+1<len (o (l e k WG)):=by rw[he,q];exact hk
    simp only[H,Bool.false_eq_true,↓reduceIte,jW,↓reduceDIte]
    refine px (fx ?_) rfl;simp only[l,he,q]
  have W4:∀(r:ℕ) (hr:r<len e),Equiv.Perm.SameCycle J (l e (len e-1) (Cf (z9 e) Er),true)
    (l e (len e-1-r) (by omega),true):=by
   intro r
   induction r with
   | zero=>intro _;exact Equiv.Perm.SameCycle.refl _ _
   | succ r ih=>
    intro hr;have Wd:r<len e:=Nat.lt_of_succ_lt hr;have jO:len e-1-r<len e:=by omega
    refine Equiv.Perm.SameCycle.trans (ih Wd) ⟨1,?_⟩;rw[zpow_one]
    change H (l e (len e-1-r) jO,true)=_;obtain⟨he,q⟩:=U e (len e-1-r) jO
    have jo:B (l e (len e-1-r) jO)≠0:=by rw[q];omega
    simp only[H,↓reduceIte,jo,↓reduceDIte];refine px (fx ?_) rfl;simp only[l,he,q];omega
  cases b with
  | false=>
   dsimp only[C,T];simp only[Bool.false_eq_true,↓reduceIte]
   have h1:Equiv.Perm.SameCycle J (l e 0 (z9 e),false) (e',false):=by rw[←Uj];exact WS t ht
   have h2:=WS (len e-1) (Cf (z9 e) Er)
   exact⟨h1,Equiv.Perm.SameCycle.trans (Equiv.Perm.SameCycle.symm h1) h2⟩
  | true=>
   dsimp only[C,T];simp only[↓reduceIte]
   have h1:Equiv.Perm.SameCycle J
    (l e (len e-1) (Cf (z9 e) Er),true) (e',true):=by
    have h:=W4 (len e-1-t) (by omega)
    have qr:(l e (len e-1-(len e-1-t)) (by omega),true)=(e',true):=by
      refine px ((fx ?_).trans Uj) rfl;simp only[l];omega
    rwa[qr] at h
   have h2:Equiv.Perm.SameCycle J (l e (len e-1) (Cf (z9 e) Er),true)
    (l e 0 (z9 e),true):=by
    have h:=W4 (len e-1) (Cf (z9 e) Er)
    have qr:l e (len e-1-(len e-1)) (by have:=z9 e;omega)=l e 0 (z9 e):=by apply fx;simp[l]
    rwa[qr] at h
   exact⟨h1,Equiv.Perm.SameCycle.trans (Equiv.Perm.SameCycle.symm h1) h2⟩
 have Yu:∀ d₁ d₂:Fn K.numEdges×Bool,Equiv.Perm.SameCycle K.faceNext d₁ d₂->
   Equiv.Perm.SameCycle J (C d₁) (C d₂):=by
  have dZ:∀ d:Fn K.numEdges×Bool,Equiv.Perm.SameCycle J (C d) (C (K.faceNext d)):=by
   intro⟨e,b⟩
   have Kn:Equiv.Perm.SameCycle J (C (e,b)) (T (e,b)):=by
    cases b with
    | false=>
     obtain⟨he,_⟩:=U e 0 (z9 e);have h:=(yS (l e 0 (z9 e),false)).2;dsimp only at h;rwa[he] at h
    | true=>
     have qk:len e-1<len e:=Cf (z9 e) Er;obtain⟨he,_⟩:=U e (len e-1) qk
     have h:=(yS (l e (len e-1) qk,true)).2;dsimp only at h;rwa[he] at h
   exact Equiv.Perm.SameCycle.trans Kn ⟨1,by rw[zpow_one];exact yq (e,b)⟩
  have JJ:∀(k:ℕ) (d:Fn K.numEdges×Bool),Equiv.Perm.SameCycle J (C d) (C ((K.faceNext ^ k) d)):=by
   intro k
   induction k with
   | zero=>intro d;exact Equiv.Perm.SameCycle.refl _ _
   | succ k ih=>
    intro d;rw[pow_succ',Equiv.Perm.mul_apply]
    exact Equiv.Perm.SameCycle.trans (ih d) (dZ ((K.faceNext ^ k) d))
  intro d₁ d₂ ⟨z,hz⟩
  cases z with
  | ofNat k=>
   rw[Int.ofNat_eq_natCast,H0] at hz;rw[←hz];exact JJ k d₁
  | negSucc k=>
   have du:(K.faceNext ^ (k+1)) d₂=d₁:=by
    rw[zpow_negSucc] at hz;rw[←hz];change((K.faceNext ^ (k+1))*(K.faceNext ^ (k+1))⁻¹) d₁=d₁;simp
   have h:=JJ (k+1) d₂;rw[du] at h;exact Equiv.Perm.SameCycle.symm h
 have QS:∀ d₁ d₂:Fn K.numEdges×Bool,Equiv.Perm.SameCycle K.rot d₁ d₂->
   Equiv.Perm.SameCycle Y (C d₁) (C d₂):=by
  have JJ:∀(k:ℕ) (d:Fn K.numEdges×Bool),(Y ^ k) (C d)=C ((K.rot ^ k) d):=by
   intro k
   induction k with
   | zero=>intro _;rfl
   | succ k ih=>
    intro d;rw[pow_succ',Equiv.Perm.mul_apply,ih,XX,←Equiv.Perm.mul_apply,←pow_succ']
  intro d₁ d₂ ⟨z,hz⟩
  cases z with
  | ofNat k=>
   refine⟨k,?_⟩;rw[Int.ofNat_eq_natCast,H0] at hz;rw[H0,JJ,hz]
  | negSucc k=>
   have du:(K.rot ^ (k+1)) d₂=d₁:=by
    rw[zpow_negSucc] at hz;rw[←hz];change((K.rot ^ (k+1))*(K.rot ^ (k+1))⁻¹) d₁=d₁;simp
   exact Equiv.Perm.SameCycle.symm ⟨((k+1:ℕ):ℤ),by rw[H0,JJ,du]⟩
 let Wk:Fn V'->Fn V'->Prop:=fun a b=>∃ d:Fn E'×Bool,I d=a∧I (dartRev E' d)=b
 have Yj:∀(e:Fn K.numEdges) (k:ℕ) (hk:k≤len e),Am Wk (P (K.src (e,false))) (O e k hk):=by
  intro e k
  induction k with
  | zero=>
   intro _;exact D5
  | succ k ih=>
   intro hk;have WG:k<len e:=hk;refine D4 (ih (Bu WG)) ?_;refine⟨(l e k WG,false),?_,?_⟩
   · rw[X e k WG false,Ea Aq]
   · change I (l e k WG,true)=_;rw[X e k WG true,Eb rfl]
 have YH:∀ a b,Wk a b->Wk b a:=by intro a b ⟨d,h1,h2⟩;exact⟨dartRev E' d,h2,by rwa[zT]⟩
 have Yi:∀ u v:Fn K.numVertices,Am Wk (P u) (P v):=by
  intro u v;refine Relation.ReflTransGen.head_induction_on (K.connected u v) D5 ?_
  intro a b ⟨⟨e,dir⟩,RG,U4⟩ _ ih
  have jb:Am Wk (P a) (P b):=by
   have Xe:Am Wk
    (P (K.src (e,false))) (P (K.dst (e,false))):=by
    have h:=Yj e (len e) (Ej _)
    have RH:O e (len e) (Ej _)=P (K.dst (e,false)):=by have jo:len e≠0:=Bv (z9 e);simp[O,jo]
    rwa[RH] at h
   cases dir with
   | false=>
    rw[←RG,←U4];exact Xe
   | true=>
    rw[←RG,←U4];exact yr YH Xe
  exact D7 jb ih
 have Jc:∀ x:Fn V',(∃ v:Fn K.numVertices,x=P v)∨
  (∃(e:Fn K.numEdges) (s:ℕ) (hs:s<G e),x=Zt e s hs):=by
  intro x
  by_cases jW:x.1<K.numVertices
  · exact El ⟨⟨x.1,jW⟩,fx rfl⟩
  · right;have Jt:x.1-K.numVertices<∑ e:Fn K.numEdges,G e:=by have:=x.2;dsimp only[V'] at this;omega
    obtain⟨e,s,hs,qr⟩:=jA G (x.1-K.numVertices) Jt;exact⟨e,s,hs,fx (by dsimp only[Zt];omega)⟩
 let E:Ah:={
   numVertices:=V'
   numEdges:=E',numFaces:=K.numFaces,src:=I,rot:=Y,leftFace:=RR,faces_pos:=K.faces_pos
   rot_src:=fun d=>by
    simp only[Y,Equiv.trans_apply];rw[VE (J.symm d),Af]
   rot_sameCycle:=fun d₁ d₂ hsrc=>by
    rcases j8 d₁ with⟨Jy,rfl,j6⟩|⟨e₁,jf,j6,KZ,UP⟩<;>rcases j8 d₂ with⟨Ju,rfl,yE⟩|⟨e₂,je,yE,W2,Ux⟩
    · have hc:K.src Jy=K.src Ju:=P.injective (j6.symm.trans (hsrc.trans yE))
      exact QS Jy Ju (K.rot_sameCycle Jy Ju hc)
    · exact Ez (j6.symm.trans (hsrc.trans W2)) (Qy (K.src Jy) e₂ je yE)
    · exact Ez (yE.symm.trans (hsrc.symm.trans KZ)) (Qy (K.src Ju) e₁ jf j6)
    · obtain⟨he,Ss⟩:=ZK e₁ jf j6 e₂ je yE (KZ.symm.trans (hsrc.trans W2));subst he;subst Ss
      rcases UP with rfl|rfl<;>rcases Ux with rfl|rfl
      · exact Equiv.Perm.SameCycle.refl _ _
      · exact⟨1,by rw[zpow_one];exact Yq e₁ jf j6⟩
      · exact⟨1,by rw[zpow_one];exact YV e₁ jf j6⟩
      · exact Equiv.Perm.SameCycle.refl _ _
   src_surj:=fun x=>by
    rcases Jc x with⟨v,rfl⟩|⟨e,s,hs,rfl⟩
    · obtain⟨d,rfl⟩:=K.src_surj v;exact⟨C d,yW d⟩
    · have X7:s+1<len e:=by dsimp only[G] at hs;omega
      refine⟨(l e (s+1) X7,false),?_⟩;have QQ:s+1≠0:=by omega
      have Vv:s+1≠len e:=Ch X7;rw[X e (s+1) X7 false,Ea Aq];dsimp only[O];rw[Ec QQ,Ec Vv];rfl
   leftFace_faceNext:=fun⟨e',b⟩=>by
    rw[Z4];change RR (H (e',b))=K.leftFace (o e',b)
    have UE:∀ d:Fn K.numEdges×Bool,RR (C d)=K.leftFace d:=by
     intro⟨e,dir⟩
     cases dir<;>simp[C,yA]
    cases b with
    | false=>
     by_cases J1:B e'+1<len (o e')
     · have hf:H (e',false)=(l (o e') (B e'+1) J1,false):=by
        dsimp only[H];rw[Ea Aq,Ed J1]
       rw[hf,yA (o e') (B e'+1) J1 false]
     · simp only[H,Bool.false_eq_true,↓reduceIte,J1,↓reduceDIte,UE]
       exact K.leftFace_faceNext (o e',false)
    | true=>
     by_cases QD:B e'=0
     · simp only[H,↓reduceIte,QD,↓reduceDIte,UE];exact K.leftFace_faceNext (o e',true)
     · have qk:B e'-1<len (o e'):=by have:=(Q e').1;omega
       have hf:H (e',true)=(l (o e') (B e'-1) qk,true):=by dsimp only[H];rw[Eb rfl,Ec QD]
       rw[hf,yA (o e') (B e'-1) qk true]
   leftFace_sameCycle:=fun d₁ d₂ ji=>by
    rw[Z4]
    have Gn:Equiv.Perm.SameCycle K.faceNext (o d₁.1,d₁.2) (o d₂.1,d₂.2):=K.leftFace_sameCycle _ _ ji
    exact Equiv.Perm.SameCycle.trans (Equiv.Perm.SameCycle.symm (yS d₁).1)
     (Equiv.Perm.SameCycle.trans (Yu _ _ Gn) (yS d₂).1)
   face_surj:=fun f=>by
    obtain⟨⟨e,b⟩,hf⟩:=K.face_surj f;exact⟨(l e 0 (z9 e),b),(yA e 0 (z9 e) b).trans hf⟩
   outer_nonempty:=by
    obtain⟨⟨e,b⟩,hf⟩:=K.outer_nonempty;exact⟨(l e 0 (z9 e),b),(yA e 0 (z9 e) b).trans hf⟩
   connected:=fun x y=>by
    have UH:∀ z:Fn V',∀ U9:Fn K.numVertices,Am Wk (P U9) z:=by
     intro z U9
     rcases Jc z with⟨v,rfl⟩|⟨e,s,hs,rfl⟩
     · exact Yi U9 v
     · have RH:O e (s+1) (by dsimp only[G] at hs;omega)=Zt e s hs:=by
        have QQ:s+1≠0:=by omega
        have Vv:s+1≠len e:=by dsimp only[G] at hs;omega
        dsimp only[O];rw[Ec QQ,Ec Vv];rfl
       exact D7 (Yi U9 (K.src (e,false))) (RH▸Yj e (s+1) (by dsimp only[G] at hs;omega))
    obtain⟨d₀,_⟩:=K.outer_nonempty;exact D7 (yr YH (UH x (K.src d₀))) (UH y (K.src d₀))
   euler_disk:=Kf}
 have KW:E.faceNext=J:=Z4
 have Wq:Ab C:=by
  intro⟨e₁,WH⟩ ⟨e₂,Q5⟩ h
  have hb:WH=Q5:=by cases WH<;>cases Q5<;>simp[C] at h ⊢
  subst hb
  cases WH with
  | false=>
   simp only[C,Bool.false_eq_true,↓reduceIte,Prod.mk.injEq,and_true] at h
   exact px (jk len (z9 e₁) (z9 e₂) (Fin.mk.inj h)).1 rfl
  | true=>
   simp only[C,↓reduceIte,Prod.mk.injEq,and_true] at h
   exact px (jk len (Cf (z9 e₁) Er) (Cf (z9 e₂) Er) (Fin.mk.inj h)).1 rfl
 refine⟨E,⟨{
   subLen:=len
   subLen_pos:=z9,vertMap:=P,faceEquiv:=Equiv.refl (Fn K.numFaces),chainEdge:=l
   chainEdge_inj:=fun e₁ t₁ h₁ e₂ t₂ h₂ h=>jk len h₁ h₂ (Fin.mk.inj h)
   chainEdge_surj:=fun e'=>⟨o e',B e',(Q e').1,qz e'⟩
   start_src:=fun e h=>by
    dsimp only[E];change I (l e 0 h,false)=P (K.src (e,false));rw[X e 0 h false,Ea Aq];rfl
   end_dst:=fun e h=>by
    dsimp only[E];change I (l e (len e-1) h,true)=P (K.dst (e,false));have jo:len e-1+1≠0:=by omega
    have qr:len e-1+1=len e:=by omega
    rw[X e (len e-1) h true,Eb rfl];dsimp only[O];rw[Ec jo,Ed qr]
   internal_join:=fun e t h₁ h₂=>by
    dsimp only[E];change I (l e t h₁,true)=I (l e (t+1) h₂,false)
    rw[X e t h₁ true,X e (t+1) h₂ false,Eb rfl,Ea Aq]
   internal_valence_two:=fun v' Wg=>by
    rcases Jc v' with⟨v,rfl⟩|⟨e,s,hs,rfl⟩
    · exact Ez rfl (Wg v)
    · let d₁:Fn E'×Bool:=(l e (s+1) (by dsimp only[G] at hs;omega),false)
      let d₂:Fn E'×Bool:=(l e s (by dsimp only[G] at hs;omega),true)
      have jo:d₁≠d₂:=fun h=>Bool.noConfusion (cA Prod.snd h)
      have Ws:Finset.univ.filter (fun d:Fn E'×Bool=>I d=Zt e s hs)={d₁,d₂}:=by
       ext d;simp only[Ax,Ay,true_and,Be,Bd];constructor
       · intro hd
         rcases j8 d with⟨c,rfl,Gn⟩|⟨e₂,je,yE,W2,Y7⟩
         · exact Ez (Gn.symm.trans hd) (Qy (K.src c) e s hs)
         · obtain⟨he,Ss⟩:=ZK e₂ je yE e s hs (W2.symm.trans hd);subst he;subst Ss;exact Y7
       · have QQ:s+1≠0:=by omega
         have Vv:s+1≠len e:=by dsimp only[G] at hs;omega
         rintro(rfl|rfl)
         · dsimp only[d₁];rw[X e (s+1) (by dsimp only[G] at hs;omega) false,Ea Aq]
           dsimp only[O];rw[Ec QQ,Ec Vv];rfl
         · dsimp only[d₂];rw[X e s (by dsimp only[G] at hs;omega) true,Eb rfl]
           dsimp only[O];rw[Ec QQ,Ec Vv];rfl
      change(Finset.univ.filter (fun d:Fn E'×Bool=>I d=Zt e s hs)).card=2;rw[Ws,Finset.card_pair jo]
   original_degree:=fun v=>by
    have Ws:Finset.univ.filter (fun d':Fn E'×Bool=>I d'=P v)=(Finset.univ.filter
      (fun d:Fn K.numEdges×Bool=>K.src d=v)).image C:=by
     ext d';simp only[Ax,Ay,true_and,Finset.mem_image];constructor
     · intro a8
       rcases j8 d' with⟨d,rfl,c0⟩|⟨e,s,hs,hv,_⟩
       · exact⟨d,P.injective (c0.symm.trans a8),rfl⟩
       · exact Ez (a8.symm.trans hv) (Qy v e s hs)
     · rintro⟨d,rfl,rfl⟩;exact yW d
    change(Finset.univ.filter (fun d':Fn E'×Bool=>I d'=P v)).card=_;rw[Ws,Bc _ Wq];rfl
   chain_leftFace:=fun e b t h=>by
    dsimp only[E];change RR (l e t h,b)=Option.map (Equiv.refl _) (K.leftFace (e,b))
    rw[yA e t h b];cases K.leftFace (e,b)<;>rfl
   chain_step_faceNext:=fun e t h₁ h₂=>by
    rw[KW];constructor
    · change H (l e t h₁,false)=_;obtain⟨he,q⟩:=U e t h₁
      have jW:B (l e t h₁)+1<len (o (l e t h₁)):=by rw[he,q];exact h₂
      simp only[H,Bool.false_eq_true,↓reduceIte,jW,↓reduceDIte]
      refine px (fx ?_) rfl;simp only[l,he,q]
    · change H (l e (t+1) h₂,true)=_;obtain⟨he,q⟩:=U e (t+1) h₂
      have jo:B (l e (t+1) h₂)≠0:=by rw[q];omega
      simp only[H,↓reduceIte,jo,↓reduceDIte]
      refine px (fx ?_) rfl;simp only[l,he,q,Nat.add_sub_cancel]
   chain_exit_faceNext:=fun⟨e,b⟩ h₁ h₂=>by
    rw[KW]
    have Kn:(l e (if b then 0 else len e-1) h₁,b)=T (e,b):=by cases b<;>rfl
    have b9:∀(c:Fn K.numEdges×Bool) (hc:(if c.2 then len c.1-1 else 0)<len c.1),
     (l c.1 (if c.2 then len c.1-1 else 0) hc,c.2)=C c:=by
     rintro⟨e₂,_|_⟩ _<;>rfl
    rw[Kn,b9 (K.faceNext (e,b)) h₂]
    exact yq (e,b)},rfl⟩⟩
private lemma pElS (K : Ah) : K.IsOneRelatorRealizable↔ ∃ E:Ah,
   Nonempty (IsEdgeSubdivision K E)∧Nonempty (ElementaryOneRelatorDiagram E):=by
 constructor
 · rintro⟨R⟩;obtain⟨E,⟨S,hSlen⟩⟩:=buildEdgeSubdivision K R.edgeLen R.edgeLen_pos
   have hL:0<R.relLen:=R.cycReduced.1;have SF:0<R.numGens:=Fin.pos (R.relator 0).1
   let Wm:FL R.numGens:=(⟨0,SF⟩,true)
   let l:Fn E.numEdges->Fn K.numEdges:=fun e'=>D9 (S.chainEdge_surj e')
   let o:Fn E.numEdges->ℕ:=fun e'=>D9 (Ep (S.chainEdge_surj e'))
   have jR:∀ e':Fn E.numEdges,∃ h:o e'<S.subLen (l e'),S.chainEdge (l e') (o e') h=e':=
    fun e'=>Ep (Ep (S.chainEdge_surj e'))
   have Qk:∀ e t (h:t<S.subLen e),l (S.chainEdge e t h)=e∧o (S.chainEdge e t h)=t:=by
    intro e t h;obtain⟨h',qr⟩:=jR (S.chainEdge e t h);exact S.chainEdge_inj _ _ h' e t h qr
   have JD:∀(e':Fn E.numEdges) (b:Bool),
    E.leftFace (e',b)=Option.map S.faceEquiv (K.leftFace (l e',b)):=by
    intro e' b;obtain⟨ht,qr⟩:=jR e'
    conv_lhs=>rw[←qr]
    exact S.chain_leftFace (l e') b (o e') ht
   let B:Fn E.numEdges×Bool->ℕ:=fun d=>if d.2 then S.subLen (l d.1)-1-o d.1 else o d.1
   let dartSlot:Fn E.numEdges×Bool->ZM R.relLen:=fun d=>match K.leftFace (l d.1,d.2) with
    | some f=>dartRelatorSlot (R.faceOrient f) (R.dartStart (l d.1,d.2)) (B d)| none=>0
   let edgeLit:Fn E.numEdges->FL R.numGens:=fun e'=>match K.leftFace (l e',false) with
    | some f₀=>dartRelatorLabel R.relator (R.faceOrient f₀) (R.dartStart (l e',false))
     (o e')
    | none=>
     match K.leftFace (l e',true) with
     | some f₁=>
      freeLiteralInv (dartRelatorLabel R.relator (R.faceOrient f₁)
       (R.dartStart (l e',true)) (S.subLen (l e')-1-o e'))
     | none=>Wm
   have Vj:∀(m t:ℕ),t+1=m->((t:ℕ):ZM R.relLen)+1=(m:ZM R.relLen):=by
    intro m t h;rw[←h,Eh,Nat.cast_one]
   refine⟨E,⟨S⟩,⟨{
     numGens:=R.numGens
     relLen:=R.relLen,relator:=R.relator,cycReduced:=R.cycReduced,edgeLit:=edgeLit
     faceOrient:=fun G=>R.faceOrient (S.faceEquiv.symm G),dartSlot:=dartSlot
     face_card:=fun G=>by
      set f:Fn K.numFaces:=S.faceEquiv.symm G;
       have SV:S.faceEquiv f=G:=S.faceEquiv.apply_symm_apply G
      let r:=Finset.univ.filter (fun d:Fn K.numEdges×Bool=>K.leftFace d=some f)
      let q:Fn K.numEdges×Bool->Fs (Fn E.numEdges×Bool):=fun d=>
       (Finset.range (S.subLen d.1)).attach.image
        (fun⟨t,ht⟩=>(S.chainEdge d.1 t (Finset.mem_range.mp ht),d.2))
      have X:∀ d:Fn K.numEdges×Bool,(q d).card=S.subLen d.1:=by
       intro d;dsimp only[q];rw[Bc]
       · rw[Finset.card_attach,Finset.card_range]
       · intro⟨t₁,h₁⟩ ⟨t₂,h₂⟩ qr
         apply Subtype.ext
         exact(S.chainEdge_inj d.1 t₁ _ d.1 t₂ _ (cA Prod.fst qr)).2
      have VX:(r:Set (Fn K.numEdges×Bool)).PairwiseDisjoint q:=by
       intro d₁ _ d₂ _ jo;change Disjoint _ _;rw[Finset.disjoint_left];intro x QK Qt
       simp only[q,Finset.mem_image,Finset.mem_attach,true_and,Subtype.exists] at QK Qt
       rcases QK with⟨t₁,T,Z⟩
       rcases Qt with⟨t₂,C,ZX⟩
       have qr:(S.chainEdge d₂.1 t₂ (Finset.mem_range.mp C),d₂.2)=
        (S.chainEdge d₁.1 t₁ (Finset.mem_range.mp T),d₁.2):=ZX.trans Z.symm
       have hb:d₂.2=d₁.2:=cA (fun p:Fn E.numEdges×Bool=>p.2) qr
       have he:d₂.1=d₁.1:=(S.chainEdge_inj d₂.1 t₂ (Finset.mem_range.mp C) d₁.1 t₁
         (Finset.mem_range.mp T) (cA Prod.fst qr)).1
       exact jo (px he.symm hb.symm)
      have Wo:Finset.univ.filter (fun d':Fn E.numEdges×Bool=>E.leftFace d'=some G)=r.biUnion q:=by
       ext ⟨e',b⟩
       simp only[Ax,Ay,true_and,Finset.mem_biUnion,r,q,
        Finset.mem_image,Finset.mem_attach,Subtype.exists,Finset.mem_range]
       constructor
       · intro ji;rw[JD] at ji
         cases hK:K.leftFace (l e',b) with
         | none=>rw[hK] at ji;cases ji
         | some g=>
          rw[hK] at ji;have O:g=f:=S.faceEquiv.injective ((Au ji).trans SV.symm);subst O
          obtain⟨ht,qr⟩:=jR e';exact⟨(l e',b),hK,o e',ht,px qr rfl⟩
       · rintro⟨⟨e,Q5⟩,hK,t,ht,qr⟩
         cases cA Prod.snd qr
         have Jz:S.chainEdge e t ht=e':=cA Prod.fst qr;rw[←Jz,S.chain_leftFace,hK,Option.map_some,
          SV]
      change(Finset.univ.filter (fun d'=>E.leftFace d'=some G)).card=R.relLen
      rw[Wo,Finset.card_biUnion VX]
      calc
       ∑ d∈r,(q d).card=∑ d∈r,S.subLen d.1:=Bf rfl (fun d _=>X d)
       _ = R.relLen:=(by simp only[hSlen];exact R.face_perimeter f)
     dartSlot_faceNext:=fun⟨e',b⟩ G ji=>by
      set f:Fn K.numFaces:=S.faceEquiv.symm G
      have hK:K.leftFace (l e',b)=some f:=by
       rw[JD] at ji
       cases h:K.leftFace (l e',b) with
       | none=>rw[h] at ji;cases ji
       | some g=>
        rw[h] at ji;refine cA some ?_;dsimp only[f];rw[←Au ji,Ae]
      obtain⟨ht,Jz⟩:=jR e'
      have U:dartSlot (e',b)=dartRelatorSlot (R.faceOrient f) (R.dartStart (l e',b)) (B (e',b)):=by
       simp only[dartSlot,hK]
      have WN:K.leftFace (K.faceNext (l e',b))=some f:=by
       have h:=K.leftFace_faceNext (l e',b);change K.leftFace (K.faceNext (l e',b))=_ at h
       rwa[hK] at h
      have Ym:∀ d₂:Fn K.numEdges×Bool,K.leftFace d₂=some f->
       ∀(h₂:(if d₂.2 then S.subLen d₂.1-1 else 0)<S.subLen d₂.1),
        dartSlot (S.chainEdge d₂.1 (if d₂.2 then S.subLen d₂.1-1 else 0) h₂,d₂.2)=
         dartRelatorSlot (R.faceOrient f) (R.dartStart d₂) 0:=by
       intro⟨e₂,Q5⟩ Ux h₂
       obtain⟨QH,C⟩:=Qk e₂ _ h₂
       have Qe:B
        (S.chainEdge e₂ (if Q5 then S.subLen e₂-1 else 0) h₂,Q5)=0:=by
        cases Q5
        · dsimp only[B];rw[Ea Aq];simpa using C
        · dsimp only[B];rw[Eb rfl,QH]
          have Rj:o (S.chainEdge e₂ (S.subLen e₂-1) h₂)=S.subLen e₂-1:=by simpa using C
          rw[Rj,Nat.sub_self]
       simp only[dartSlot,QH,Ux,Qe]
      have YS:∀(d₁:Fn K.numEdges×Bool),K.leftFace d₁=some f->
       dartRelatorSlot (R.faceOrient f) (R.dartStart (K.faceNext d₁)) 0=if R.faceOrient f then
         dartRelatorSlot (R.faceOrient f) (R.dartStart d₁) (S.subLen d₁.1-1)+1
        else dartRelatorSlot (R.faceOrient f) (R.dartStart d₁) (S.subLen d₁.1-1)-1:=by
       intro d₁ UP;have Y:=R.dartStart_faceNext d₁ f UP;rw[←hSlen] at Y
       have gD:=Vj (S.subLen d₁.1) (S.subLen d₁.1-1)
        (by have:0<S.subLen d₁.1:=hSlen▸R.edgeLen_pos d₁.1;omega)
       cases ho:R.faceOrient f
       · simp only[dartRelatorSlot,ho,Bool.false_eq_true,↓reduceIte,Y,Nat.cast_zero,sub_zero]
         rw[←gD];simp[sub_eq_add_neg,add_assoc,add_comm,add_left_comm]
       · simp only[dartRelatorSlot,ho,↓reduceIte,Y,Nat.cast_zero,add_zero];rw[←gD,Ee]
      cases b with
      | false=>
       by_cases J1:o e'+1<S.subLen (l e')
       · have Ys:=(S.chain_step_faceNext (l e') (o e') ht J1).1;rw[Jz] at Ys
         obtain⟨QH,C⟩:=Qk (l e') (o e'+1) J1;rw[Ys,U]
         simp only[dartSlot,QH,hK,B,Bool.false_eq_true,↓reduceIte,C]
         cases R.faceOrient f<;>simp only[dartRelatorSlot,Bool.false_eq_true,↓reduceIte,
           Eh,Nat.cast_one,sub_sub,add_assoc]
       · have q2:o e'=S.subLen (l e')-1:=by omega
         have h₁:(if false then 0 else S.subLen (l e')-1)<S.subLen (l e'):=
          Cf (hSlen▸R.edgeLen_pos _) Er
         have h₂:(if(K.faceNext (l e',false)).2 then S.subLen (K.faceNext (l e',false)).1-1 else 0)<
          S.subLen (K.faceNext (l e',false)).1:=by
          split_ifs
          · exact Cf (hSlen▸R.edgeLen_pos _) Er
          · exact hSlen▸R.edgeLen_pos _
         have Ys:=S.chain_exit_faceNext (l e',false) h₁ h₂
         have P:S.chainEdge (l e') (if false then 0 else S.subLen (l e')-1) h₁=e':=by
          exact De ((show ∀(y2 Ja:ℕ) (hk:y2=Ja) (a:y2<S.subLen (l e'))
           (c:Ja<S.subLen (l e')),S.chainEdge (l e') y2 a=
           S.chainEdge (l e') Ja c from fun _ _ hk _ _=>by subst hk;rfl)
           _ _ q2.symm _ _) Jz
         rw[P] at Ys;rw[Ys,Ym _ WN h₂,U];simp only[B,Bool.false_eq_true,↓reduceIte,q2]
         exact YS (l e',false) hK
      | true=>
       by_cases QD:o e'=0
       · have h₁:(if true then 0 else S.subLen (l e')-1)<S.subLen (l e'):=by
          simpa only[↓reduceIte,hSlen] using R.edgeLen_pos (l e')
         have h₂:(if(K.faceNext (l e',true)).2 then S.subLen (K.faceNext (l e',true)).1-1 else 0)<
          S.subLen (K.faceNext (l e',true)).1:=by
          split_ifs
          · exact Cf (hSlen▸R.edgeLen_pos _) Er
          · exact hSlen▸R.edgeLen_pos _
         have Ys:=S.chain_exit_faceNext (l e',true) h₁ h₂
         have P:S.chainEdge (l e') (if true then 0 else S.subLen (l e')-1) h₁=e':=by
          exact De ((show ∀(y2 Ja:ℕ) (hk:y2=Ja) (a:y2<S.subLen (l e'))
           (c:Ja<S.subLen (l e')),S.chainEdge (l e') y2 a=
           S.chainEdge (l e') Ja c from fun _ _ hk _ _=>by subst hk;rfl)
           _ _ QD.symm _ _) Jz
         rw[P] at Ys;rw[Ys,Ym _ WN h₂,U];simp only[B,↓reduceIte,QD,Nat.sub_zero]
         exact YS (l e',true) hK
       · have jO:o e'-1<S.subLen (l e'):=by omega
         have Ys:=(S.chain_step_faceNext (l e') (o e'-1) jO (by omega)).2
         have P:S.chainEdge (l e') (o e'-1+1) (by omega)=e':=by
           exact De ((show ∀(y2 Ja:ℕ) (hk:y2=Ja) (a:y2<S.subLen (l e'))
            (c:Ja<S.subLen (l e')),S.chainEdge (l e') y2 a=
            S.chainEdge (l e') Ja c from fun _ _ hk _ _=>by subst hk;rfl)
            _ _ (by omega) _ _) Jz
         rw[P] at Ys;obtain⟨QH,C⟩:=Qk (l e') (o e'-1) jO;rw[Ys,U]
         have Kg:S.subLen (l e')-1-(o e'-1)=S.subLen (l e')-1-o e'+1:=by omega
         simp only[dartSlot,QH,hK,B,↓reduceIte,C,Kg]
         cases R.faceOrient f<;>simp only[dartRelatorSlot,Bool.false_eq_true,↓reduceIte,
            Eh,Nat.cast_one,sub_sub,add_assoc]
     dart_label_eq:=fun⟨e',b⟩ G ji=>by
      set f:Fn K.numFaces:=S.faceEquiv.symm G
      have hK:K.leftFace (l e',b)=some f:=by
       rw[JD] at ji
       cases h:K.leftFace (l e',b) with
       | none=>rw[h] at ji;cases ji
       | some g=>
        rw[h] at ji;refine cA some ?_;dsimp only[f];rw[←Au ji,Ae]
      obtain⟨ht,_⟩:=jR e'
      cases b with
      | false=>
       simp only[Bool.false_eq_true,↓reduceIte,edgeLit,dartSlot,hK,B,dartRelatorLabel]
      | true=>
       simp only[↓reduceIte,edgeLit,dartSlot,hK,B]
       cases hK0:K.leftFace (l e',false) with
       | none=>
        simp only[zf,dartRelatorLabel]
       | some f₀=>
        simp only;have gv:=R.shared_edge_label (l e') f₀ f (o e') (hSlen▸ht) hK0 hK
        simp only[←hSlen] at gv;rw[←gv,dartRelatorLabel]
     internal_reduced:=fun e' R6 Sh z2 zQ=>by
      set f₀:Fn K.numFaces:=S.faceEquiv.symm R6;set f₁:Fn K.numFaces:=S.faceEquiv.symm Sh
      have KV:K.leftFace (l e',false)=some f₀:=by
       rw[JD] at z2
       cases h:K.leftFace (l e',false) with
       | none=>rw[h] at z2;cases z2
       | some g=>
        rw[h] at z2;refine cA some ?_;dsimp only[f₀];rw[←Au z2,Ae]
      have Ge:K.leftFace (l e',true)=some f₁:=by
       rw[JD] at zQ
       cases h:K.leftFace (l e',true) with
       | none=>rw[h] at zQ;cases zQ
       | some g=>
        rw[h] at zQ;refine cA some ?_;dsimp only[f₁];rw[←Au zQ,Ae]
      obtain⟨ht,_⟩:=jR e';simp only[dartSlot,KV,Ge,B,Bool.false_eq_true,↓reduceIte]
      have JG:=R.shared_edge_reduced (l e') f₀ f₁ (o e') (hSlen▸ht) KV Ge
      simpa only[←hSlen] using JG}⟩⟩
 · rintro⟨E,⟨S⟩,⟨D⟩⟩
   let H:Fn K.numEdges×Bool->Fn E.numEdges×Bool:=fun d=>
    (S.chainEdge d.1 (if d.2 then S.subLen d.1-1 else 0)
     (by
        cases d.2
        · exact S.subLen_pos d.1
        · exact Cf (S.subLen_pos d.1) Er),
     d.2)
   let fo:Fn K.numFaces->Bool:=fun f=>D.faceOrient (S.faceEquiv f)
   let ds:Fn K.numEdges×Bool->ZM D.relLen:=fun d=>if h:∃ f:Fn K.numFaces,K.leftFace d=some f then
     let f:=D9 h
     if fo f then D.dartSlot (H d) else D.dartSlot (H d)+1
    else 0
   have WD:∀(d:Fn K.numEdges×Bool) (f:Fn K.numFaces),K.leftFace d=some f->
     ds d=if fo f then D.dartSlot (H d) else D.dartSlot (H d)+1:=by
    intro d f hf;have Kn:∃ g,K.leftFace d=some g:=⟨f,hf⟩;have O:D9 Kn=f:=Au ((Ep Kn).symm.trans hf)
    simp only[ds,Ed Kn,O]
   have JR:∀(e:Fn K.numEdges) (f:Fn K.numFaces),K.leftFace (e,false)=some f->
    ∀(t:ℕ) (ht:t<S.subLen e),D.dartSlot (S.chainEdge e t ht,false)=
      dartRelatorSlot (fo f) (ds (e,false)) t:=by
    intro e f hf t
    induction t with
    | zero=>
     intro ht;rw[WD (e,false) f hf]
     cases fo f<;>simp[dartRelatorSlot,H]
    | succ t ih=>
     intro ht;have QD:t<S.subLen e:=Nat.lt_of_succ_lt ht;
      have jb:=(S.chain_step_faceNext e t QD ht).1
     have Q:E.leftFace (S.chainEdge e t QD,false)=some (S.faceEquiv f):=by
      rw[S.chain_leftFace,hf];rfl
     have J:=D.dartSlot_faceNext _ (S.faceEquiv f) Q;rw[jb,ih QD] at J;rw[J]
     change(if fo f then _ else _)=_
     cases fo f<;>simp only[dartRelatorSlot,Bool.false_eq_true,↓reduceIte,
       Eh,Nat.cast_one,sub_sub,add_assoc]
   have Qq:∀(e:Fn K.numEdges) (f:Fn K.numFaces),K.leftFace (e,
    true)=some f->∀(s:ℕ) (hs:s<S.subLen e),
     D.dartSlot (S.chainEdge e (S.subLen e-1-s) (by omega),true)=
       dartRelatorSlot (fo f) (ds (e,true)) s:=by
    intro e f hf s
    induction s with
    | zero=>
     intro hs;rw[WD (e,true) f hf]
     have b5:H (e,true)=(S.chainEdge e (S.subLen e-1-0) (by omega),true):=rfl
     have Gv:H (e,true)=(S.chainEdge e (S.subLen e-1-0) (by omega),true):=by
      dsimp only[H];simp only[↓reduceIte,Nat.sub_zero]
     cases fo f<;>simp only[dartRelatorSlot,Bool.false_eq_true,↓reduceIte,←Gv,
      Nat.cast_zero,add_zero,sub_zero,add_sub_cancel_right]
    | succ s ih=>
     intro hs;have bA:s<S.subLen e:=Nat.lt_of_succ_lt hs
     have h1:S.subLen e-1-(s+1)<S.subLen e:=by omega
     have h2:S.subLen e-1-(s+1)+1<S.subLen e:=by omega
     have jb:=(S.chain_step_faceNext e (S.subLen e-1-(s+1)) h1 h2).2
     have GT:S.chainEdge e (S.subLen e-1-(s+1)+1) h2=S.chainEdge e (S.subLen e-1-s) (by omega):=
      (show ∀(a b:ℕ) (h:a=b) (ha:a<S.subLen e) (hb:b<S.subLen e),
       S.chainEdge e a ha=S.chainEdge e b hb from fun _ _ h _ _=>by subst h;rfl)
       _ _ (by omega) _ _
     rw[GT] at jb
     have Q:E.leftFace (S.chainEdge e (S.subLen e-1-s) (by omega),true)=
        some (S.faceEquiv f):=by rw[S.chain_leftFace,hf];rfl
     have J:=D.dartSlot_faceNext _ (S.faceEquiv f) Q;rw[jb,ih bA] at J;rw[J]
     change(if fo f then _ else _)=_
     cases fo f<;>simp only[dartRelatorSlot,Bool.false_eq_true,↓reduceIte,
        Eh,Nat.cast_one,sub_sub,add_assoc]
   refine⟨{
     numGens:=D.numGens
     relLen:=D.relLen,relator:=D.relator,cycReduced:=D.cycReduced,edgeLen:=S.subLen
     edgeLen_pos:=S.subLen_pos,faceOrient:=fo,dartStart:=ds
     face_perimeter:=fun f=>by
      let r:=Finset.univ.filter (fun d:Fn K.numEdges×Bool=>K.leftFace d=some f)
      let q:Fn K.numEdges×Bool->Fs (Fn E.numEdges×Bool):=fun d=>
       (Finset.range (S.subLen d.1)).attach.image
        (fun⟨t,ht⟩=>(S.chainEdge d.1 t (Finset.mem_range.mp ht),d.2))
      have X:∀ d:Fn K.numEdges×Bool,(q d).card=S.subLen d.1:=by
       intro d;dsimp only[q];rw[Bc]
       · rw[Finset.card_attach,Finset.card_range]
       · intro⟨t₁,_⟩ ⟨t₂,_⟩ qr
         exact Subtype.ext (S.chainEdge_inj d.1 t₁ _ d.1 t₂ _ (cA Prod.fst qr)).2
      have VX:(r:Set (Fn K.numEdges×Bool)).PairwiseDisjoint q:=by
       intro d₁ _ d₂ _ jo;change Disjoint _ _;rw[Finset.disjoint_left];intro x QK Qt
       simp only[q,Finset.mem_image,Finset.mem_attach,true_and,Subtype.exists] at QK Qt
       rcases QK with⟨t₁,T,Z⟩
       rcases Qt with⟨t₂,C,ZX⟩
       have qr:=ZX.trans Z.symm
       exact jo (px
        (S.chainEdge_inj d₂.1 t₂ (Finset.mem_range.mp C) d₁.1 t₁
         (Finset.mem_range.mp T) (cA Prod.fst qr)).1.symm
        (cA Prod.snd qr).symm)
      have Wo:r.biUnion q=Finset.univ.filter
       (fun d':Fn E.numEdges×Bool=>E.leftFace d'=some (S.faceEquiv f)):=by
       ext ⟨e',b⟩;simp only[Finset.mem_biUnion,Ax,Ay,true_and]
       simp only[r,q,Ax,Ay,true_and,Finset.mem_image,
        Finset.mem_attach,Subtype.exists,Finset.mem_range]
       constructor
       · rintro⟨⟨e,Q5⟩,hK,t,ht,qr⟩;have RK:Q5=b:=cA Prod.snd qr;subst RK
         have Jz:S.chainEdge e t ht=e':=cA Prod.fst qr;rw[←Jz,S.chain_leftFace,hK];rfl
       · intro ji;obtain⟨e,t,ht,rfl⟩:=S.chainEdge_surj e';rw[S.chain_leftFace] at ji
         cases hK:K.leftFace (e,b) with
         | none=>rw[hK] at ji;cases ji
         | some g=>
          rw[hK] at ji;have O:g=f:=S.faceEquiv.injective (Au ji);subst O;exact⟨(e,b),hK,t,ht,rfl⟩
      calc
       ∑ d∈r,S.subLen d.1=∑ d∈r,(q d).card:=Bf rfl (fun d _=>(X d).symm)
       _ = (r.biUnion q).card:=(Finset.card_biUnion VX).symm
       _ = E.faceDegree (S.faceEquiv f):=by rw[Wo];rfl
       _ = D.relLen:=D.face_card (S.faceEquiv f)
     dartStart_faceNext:=fun⟨e,b⟩ f hf=>by
      have Kj:K.leftFace (K.faceNext (e,b))=some f:=by
       have h:=K.leftFace_faceNext (e,b);change K.leftFace (K.faceNext (e,b))=_ at h;rwa[hf] at h
      have h₁:(if b then 0 else S.subLen e-1)<S.subLen e:=by
       split_ifs
       · exact S.subLen_pos e
       · exact Cf (S.subLen_pos e) Er
      have h₂:(if(K.faceNext (e,b)).2 then S.subLen (K.faceNext (e,b)).1-1 else 0)<
       S.subLen (K.faceNext (e,b)).1:=by
       split_ifs
       · exact Cf (S.subLen_pos _) Er
       · exact S.subLen_pos _
      have S8:=S.chain_exit_faceNext (e,b) h₁ h₂
      have Q:E.leftFace (S.chainEdge e (if b then 0 else S.subLen e-1) h₁,b)=
       some (S.faceEquiv f):=by rw[S.chain_leftFace,hf];rfl
      have I:=D.dartSlot_faceNext _ (S.faceEquiv f) Q;rw[S8] at I
      have Wj:D.dartSlot (S.chainEdge e (if b then 0 else S.subLen e-1) h₁,b)=
       dartRelatorSlot (fo f) (ds (e,b)) (S.subLen e-1):=by
       cases b with
       | false=>exact JR e f hf (S.subLen e-1) h₁
       | true=>
        have h:=Qq e f hf (S.subLen e-1) (Cf (S.subLen_pos e) Er)
        have Jz:S.chainEdge e (S.subLen e-1-(S.subLen e-1))
         (by have:=S.subLen_pos e;omega)=
         S.chainEdge e (if true then 0 else S.subLen e-1) h₁:=by
         exact(show ∀(a b:ℕ) (h:a=b) (ha:a<S.subLen e) (hb:b<S.subLen e),
          S.chainEdge e a ha=S.chainEdge e b hb from fun _ _ h _ _=>by subst h;rfl)
          _ _ (Nat.sub_self _) _ _
        rwa[Jz] at h
      rw[Wj] at I
      have Kb:(S.chainEdge (K.faceNext (e,b)).1
       (if(K.faceNext (e,b)).2 then S.subLen (K.faceNext (e,b)).1-1 else 0) h₂,
       (K.faceNext (e,b)).2)=H (K.faceNext (e,b)):=rfl
      rw[Kb] at I;rw[WD (K.faceNext (e,b)) f Kj]
      have ZN :
       ((S.subLen e-1:ℕ):ZM D.relLen)+1=(S.subLen e:ZM D.relLen):=by
       have h1:=cA (Nat.cast (R:=ZM D.relLen)) (Bm (S.subLen_pos e))
       simpa only[Eh,Nat.cast_one] using h1
      change(if fo f then _ else _)=_;change _=if fo f then _ else _ at I
      cases hfo:fo f
      · simp only[hfo,Bool.false_eq_true,↓reduceIte,I,dartRelatorSlot]
        rw[←ZN,←add_sub_right_comm,add_sub_cancel_right,sub_sub,add_comm 1]
      · simp only[hfo,↓reduceIte,I,dartRelatorSlot];rw[Ee,ZN]
     shared_edge_label:=fun e f₀ f₁ t ht hf₀ hf₁=>by
      let e':Fn E.numEdges:=S.chainEdge e t ht
      have z2:E.leftFace (e',false)=some (S.faceEquiv f₀):=by rw[S.chain_leftFace,hf₀];rfl
      have zQ:E.leftFace (e',true)=some (S.faceEquiv f₁):=by rw[S.chain_leftFace,hf₁];rfl
      have XO:=D.dart_label_eq (e',false) (S.faceEquiv f₀) z2
      have XV:=D.dart_label_eq (e',true) (S.faceEquiv f₁) zQ
      simp only[Bool.false_eq_true,↓reduceIte] at XO XV
      have WV:D.dartSlot (e',false)=dartRelatorSlot (fo f₀) (ds (e,false)) t:=JR e f₀ hf₀ t ht
      have j6:D.dartSlot (e',true)=dartRelatorSlot (fo f₁) (ds (e,true)) (S.subLen e-1-t):=by
       have h:=Qq e f₁ hf₁ (S.subLen e-1-t) (by omega)
       have Jz:S.chainEdge e (S.subLen e-1-(S.subLen e-1-t)) (by omega)=e':=by
         exact(show ∀(a b:ℕ) (h:a=b) (ha:a<S.subLen e) (hb:b<S.subLen e),
          S.chainEdge e a ha=S.chainEdge e b hb from fun _ _ h _ _=>by subst h;rfl)
          _ _ (by omega) _ _
       rwa[Jz] at h
      rw[WV] at XO;rw[j6] at XV;rw[dartRelatorLabel,dartRelatorLabel]
      change(if D.faceOrient (S.faceEquiv f₁) then _ else _)=
       freeLiteralInv (if D.faceOrient (S.faceEquiv f₀) then _ else _)
      rw[←XV,←XO]
     shared_edge_reduced:=fun e f₀ f₁ t ht hf₀ hf₁=>by
      let e':Fn E.numEdges:=S.chainEdge e t ht
      have z2:E.leftFace (e',false)=some (S.faceEquiv f₀):=by rw[S.chain_leftFace,hf₀];rfl
      have zQ:E.leftFace (e',true)=some (S.faceEquiv f₁):=by rw[S.chain_leftFace,hf₁];rfl
      have JG:=D.internal_reduced e' (S.faceEquiv f₀) (S.faceEquiv f₁) z2 zQ
      have WV:D.dartSlot (e',false)=dartRelatorSlot (fo f₀) (ds (e,false)) t:=JR e f₀ hf₀ t ht
      have j6:D.dartSlot (e',true)=dartRelatorSlot (fo f₁) (ds (e,true)) (S.subLen e-1-t):=by
       have h:=Qq e f₁ hf₁ (S.subLen e-1-t) (by omega)
       have Jz:S.chainEdge e (S.subLen e-1-(S.subLen e-1-t)) (by omega)=e':=by
         exact(show ∀(a b:ℕ) (h:a=b) (ha:a<S.subLen e) (hb:b<S.subLen e),
          S.chainEdge e a ha=S.chainEdge e b hb from fun _ _ h _ _=>by subst h;rfl)
          _ _ (by omega) _ _
       rwa[Jz] at h
      rwa[WV,j6] at JG}⟩
private lemma JC (P : Fn 6 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2)
 (h3 : P 3) (h4 : P 4) (h5 : P 5) :∀ x,P x:=fun⟨k,_⟩=>by
 rcases k with _|_|_|_|_|_|_<;>first|assumption|omega
private abbrev qt :zc where
 V:=4
 E:=6
 F:=3
 faces_pos:=by omega
 euler:=by omega
 src d:=match d.1.1,d.2 with
  | 0,false=>0|0,true=>1| 1,false=>1|1,true=>2| 2,false=>2|2,true=>0| 3,false=>0|3,true=>3
  | 4,false=>1|4,true=>3| _,false=>2|_,true=>3
 lf d:=match d.1.1,d.2 with
  | 0,false=>some 0|0,true=>none| 1,false=>some 1|1,true=>none| 2,false=>some 2|2,true=>none
  | 3,false=>some 2|3,true=>some 0| 4,false=>some 0|4,true=>some 1| _,false=>some 1|_,true=>some 2
 qF0 o:=match o with
  | none=>[(0,true),(2,true),(1,true)]
  | some f=>
   if f.1=0 then [(3,true),(0,false),(4,false)]
   else if f.1=1 then [(4,true),(1,false),(5,false)]
   else [(5,true),(2,false),(3,false)]
 qP0 d:=match d.1.1,d.2 with
  | 3,true=>0|0,false=>1|4,false=>2| 4,true=>0|1,false=>1|5,false=>2
  | 5,true=>0|2,false=>1|3,false=>2| 0,true=>0|2,true=>1|_,_=>2
 hfpos:=by
  have h0:0<3:=by omega
  have h1:1<3:=by omega
  have h2:2<3:=by omega
  rintro⟨⟨_|_|_|_|_|_|e,he⟩,_|_⟩<;>first|omega|exact h0|exact h1|exact h2
 hfget:=by rintro⟨⟨_|_|_|_|_|_|e,he⟩,_|_⟩<;>first|rfl|omega
 hftag:=by
  rintro(_|⟨_|_|_|f,hf⟩) i hi<;>
   first|omega|(rcases i with _|_|_|_<;>first|(change _+3<3 at hi;omega)|rfl)
 qfd:=by
  have Km:∀ a b c:Fn 6×Bool,a.1.1≠b.1.1->a.1.1≠c.1.1->b.1.1≠c.1.1->
   [a,b,c].Nodup:=fun a b c h1 h2 h3=>by
   have ne:∀{x y:Fn 6×Bool},x.1.1≠y.1.1->x≠y:=fun h e=>h (cA (fun z=>z.1.1) e)
   simp[ne h1,ne h2,ne h3]
  rintro(_|⟨_|_|_|f,hf⟩)<;>first|omega|(apply Km<;>intro h<;>cases h)
 qfn:=by rintro(_|⟨_|_|_|f,hf⟩)<;>first|omega|exact Nat.zero_lt_succ 2
 qfc:=by
  have RZ:∀(P:Fn 3->Prop),P 0->P 1->P 2->∀ x,P x:=
   fun P h0 h1 h2 ⟨k,hk⟩=>by rcases k with _|_|_|_<;>first|assumption|omega
  rintro(_|f)
  · rintro(_|_|_|k) hi<;>first|rfl|exact Ez hi (Nat.not_lt.mpr (C0 3 k))
  · revert f;apply RZ<;>(rintro(_|_|_|k) hi<;>first|rfl|exact Ez hi (Nat.not_lt.mpr (C0 3 k)))
 qV0 v:=match v.1 with
  | 0=>[(0,false),(3,false),(2,true)]| 1=>[(1,false),(4,false),(0,true)]
  | 2=>[(2,false),(5,false),(1,true)]| _=>[(3,true),(4,true),(5,true)]
 qQ0 d:=match d.1.1,d.2 with
  | 0,false=>0|3,false=>1|2,true=>2| 1,false=>0|4,false=>1|0,true=>2
  | 2,false=>0|5,false=>1|1,true=>2| 3,true=>0|4,true=>1|_,_=>2
 hvpos:=by rintro⟨⟨e,he⟩,_|_⟩<;>(rcases e with _|_|_|_|_|_|e<;>first|omega|simp)
 hvget:=by rintro⟨⟨e,he⟩,_|_⟩<;>(rcases e with _|_|_|_|_|_|e<;>first|rfl|omega)
 hvtag:=by
  rintro⟨v,hv⟩ i hi
  rcases v with _|_|_|_|v<;>first|omega|(rcases i with _|_|_|i<;>
    first|rfl|(dsimp only at hi;simp at hi;omega))
 qvd:=by
  have Km:∀ a b c:Fn 6×Bool,a.1.1≠b.1.1->a.1.1≠c.1.1->b.1.1≠c.1.1->
   [a,b,c].Nodup:=fun a b c h1 h2 h3=>by
   have ne:∀{x y:Fn 6×Bool},x.1.1≠y.1.1->x≠y:=fun h e=>h (cA (fun z=>z.1.1) e)
   simp[ne h1,ne h2,ne h3]
  rintro⟨_|_|_|_|v,hv⟩<;>first|omega|(apply Km<;>intro h<;>cases h)
 qvn:=by
  rintro⟨v,hv⟩
  rcases v with _|_|_|_|v<;>first|omega|simp
 qvr:=by
  have RQ:∀(P:Fn 4->Prop),P 0->P 1->P 2->P 3->∀ v,P v:=
   fun P h0 h1 h2 h3 ⟨k,hk⟩=>by rcases k with _|_|_|_|_<;>first|assumption|omega
  apply RQ<;>intro i hi<;>(rcases i with _|_|_|_<;>first|(change _+3<3 at hi;omega)|rfl)
 conn:=by
  have Jh:∀ u v:Fn 4,u≠v->∃ d:Fn 6×Bool,(match d.1.1,d.2 with
     | 0,false=>(0:Fn 4)|0,true=>1|1,false=>1|1,true=>2| 2,false=>2|2,true=>0|3,false=>0|3,true=>3
     | 4,false=>1|4,true=>3|_,false=>2|_,true=>3)=u∧
    (match d.1.1,!d.2 with
     | 0,false=>(0:Fn 4)|0,true=>1|1,false=>1|1,true=>2| 2,false=>2|2,true=>0|3,false=>0|3,true=>3
     | 4,false=>1|4,true=>3|_,false=>2|_,true=>3)=v:=by
   rintro⟨u,hu⟩ ⟨v,hv⟩ jo
   rcases u with _|_|_|_|u<;>rcases v with _|_|_|_|v<;>first|omega|exact(jo (fx rfl)).elim | skip
   · exact⟨(0,false),fx rfl,fx rfl⟩
   · exact⟨(2,true),fx rfl,fx rfl⟩
   · exact⟨(3,false),fx rfl,fx rfl⟩
   · exact⟨(0,true),fx rfl,fx rfl⟩
   · exact⟨(1,false),fx rfl,fx rfl⟩
   · exact⟨(4,false),fx rfl,fx rfl⟩
   · exact⟨(2,false),fx rfl,fx rfl⟩
   · exact⟨(1,true),fx rfl,fx rfl⟩
   · exact⟨(5,false),fx rfl,fx rfl⟩
   · exact⟨(3,true),fx rfl,fx rfl⟩
   · exact⟨(4,true),fx rfl,fx rfl⟩
   · exact⟨(5,true),fx rfl,fx rfl⟩
  intro u v
  by_cases h:u=v
  · subst h;exact D5
  · exact D6 (Jh u v h)
private abbrev tDk :Ah:=zc.qtd qt
private lemma Zu {u v : Fn 4} (jo : u ≠ v) :tDk.Adj u v:=by
 rcases u with⟨u,hu⟩;rcases v with⟨v,hv⟩
 rcases u with _|_|_|_|u<;>rcases v with _|_|_|_|v<;>first|omega|exact(jo (fx rfl)).elim | skip
 · exact⟨(0,false),fx rfl,fx rfl⟩
 · exact⟨(2,true),fx rfl,fx rfl⟩
 · exact⟨(3,false),fx rfl,fx rfl⟩
 · exact⟨(0,true),fx rfl,fx rfl⟩
 · exact⟨(1,false),fx rfl,fx rfl⟩
 · exact⟨(4,false),fx rfl,fx rfl⟩
 · exact⟨(2,false),fx rfl,fx rfl⟩
 · exact⟨(1,true),fx rfl,fx rfl⟩
 · exact⟨(5,false),fx rfl,fx rfl⟩
 · exact⟨(3,true),fx rfl,fx rfl⟩
 · exact⟨(4,true),fx rfl,fx rfl⟩
 · exact⟨(5,true),fx rfl,fx rfl⟩
private lemma tetraDisk_isTetrahedral :tDk.IsTetrahedralDisk:=by
 have J4:∀ v:Fn 4,tDk.vertexDegree v=3:=by
  intro⟨v,hv⟩
  rw[show tDk.vertexDegree ⟨v,hv⟩=(zc.qV0 qt ⟨v,hv⟩).length from zc.qvd1 qt ⟨v,hv⟩]
  rcases v with _|_|_|_|v<;>first|omega|exact rfl
 have YE:∀ f:Fn 3,tDk.faceDegree f=3:=by
  intro⟨f,hf⟩
  rw[show tDk.faceDegree ⟨f,hf⟩=(zc.qF0 qt (some ⟨f,hf⟩)).length from zc.qfd1 qt ⟨f,hf⟩]
  rcases f with _|_|_|f<;>rfl
 refine⟨rfl,rfl,rfl,?_,?_,J4,YE⟩
 · refine⟨fun v hv=>by rw[J4 v] at hv;omega,
    fun v hv=>by rw[J4 v] at hv;omega,fun⟨f,hf⟩ d₁ d₂ h₁ h₂ hs=> ?_⟩
   apply zc.qfi1 qt (some ⟨f,hf⟩) _ h₁ h₂ hs
   have h3:∀ a b c:Fn 4,a.1≠b.1->a.1≠c.1->b.1≠c.1->[a,b,c].Nodup:=
    fun a b c h1 h2 h3=>by simp[Fin.ext_iff,h1,h2,h3]
   rcases f with _|_|_|f<;>first|omega|(apply h3<;>(intro h;cases h))
 · refine⟨?_,?_,fun v=>by rw[J4 v],fun d₁ d₂ h₁ h₂ hs=> ?_,⟨Ej 4,?_⟩⟩
   · rintro⟨⟨e,he⟩,_|_⟩<;>(rcases e with _|_|_|_|_|_|e<;>first|omega|(intro h;cases cA Fin.val h))
   · intro d₁ d₂ hs hd;refine zc.qnp1 qt (fun⟨v,hv⟩=> ?_) hs hd
     have h3:∀ a b c:Fn 4,a.1≠b.1->a.1≠c.1->b.1≠c.1->[a,b,c].Nodup:=
      fun a b c h1 h2 h3=>by simp[Fin.ext_iff,h1,h2,h3]
     rcases v with _|_|_|_|v<;>first|omega |(dsimp only[qt,List.map];apply h3<;>(intro h;cases h))
   · apply zc.qfi1 qt none _ h₁ h₂ hs
     have h3:∀ a b c:Fn 4,a.1≠b.1->a.1≠c.1->b.1≠c.1->[a,b,c].Nodup:=
      fun a b c h1 h2 h3=>by simp[Fin.ext_iff,h1,h2,h3]
     exact h3 _ _ _ (fun h=>by cases h) (fun h=>by cases h) (fun h=>by cases h)
   · intro a b u v Uv hub hva Vo
     by_cases KF:u=v
     · subst KF;exact D5
     · exact D6 ⟨Uv,hub,hva,Vo,Zu KF⟩
private lemma tetraDisk_trivalentLink : tDk.IsInteriorTrivalentLink 3 (3,true) (4,true) (5,true):=by
 have V4:=zc.toDisk_rot_getElem qt 3
 refine⟨tetraDisk_isTetrahedral.2.2.2.2.2.1 3,rfl,V4 0 (Nat.zero_lt_succ 2),
  V4 1 (Nat.succ_lt_succ (Nat.zero_lt_succ 1)),
  V4 2 (Nat.lt_succ_self 2),
  (fun h=>by cases cA Fin.val h),(fun h=>by cases cA Fin.val h),
  (fun h=>by cases cA Fin.val h),
  0,1,2,(fun h=>by cases cA Fin.val h),(fun h=>by cases cA Fin.val h),
  (fun h=>by cases cA Fin.val h),
  rfl,rfl,rfl⟩
private lemma pTt5 {K : Ah} (hK : K.IsTetrahedralDisk) (R : Ai K) :5≤R.relLen:=by
 rcases hK with⟨hV,hE,hF,hW,hP,hC,YE⟩
 have T:(Finset.univ:Fs (Fn K.numEdges×Bool)).card=12:=by simp[hE]
 have X:∀ f:Fn K.numFaces,
  (Finset.univ.filter (fun d:Fn K.numEdges×Bool=>K.leftFace d=some f)).card=3:=
  YE
 let q:=Finset.univ.filter (fun d:Fn K.numEdges×Bool=>K.leftFace d=none)
 let r:=Finset.univ.filter (fun d:Fn K.numEdges×Bool=>K.leftFace d≠none)
 have S:r=Finset.univ.biUnion
  (fun f:Fn K.numFaces=>Finset.univ.filter (fun d=>K.leftFace d=some f)):=by
  ext d;simp only[r,Ax,Ay,true_and,Finset.mem_biUnion]
  cases K.leftFace d with
  | none=>simp
  | some f=>exact⟨fun _=>⟨f,rfl⟩,fun _ h=>by cases h⟩
 have I:r.card=9:=by
  rw[S,Finset.card_biUnion]
  · simp only[X,Finset.sum_const,Finset.card_univ,Cz,hF,smul_eq_mul]
  · intro f₁ _ f₂ _ jo;change Disjoint _ _;rw[Finset.disjoint_left];intro d h₁ h₂
    simp only[Ax,Ay,true_and] at h₁ h₂;exact jo (Au (h₁.symm.trans h₂))
 have Y:q.card=3:=by
  have h:=Finset.card_filter_add_card_filter_not
   (s:=(Finset.univ:Fs (Fn K.numEdges×Bool))) (fun d=>K.leftFace d=none)
  change q.card+r.card=_ at h;rw[I,T] at h;omega
 have P:(q.image K.src).card<(Finset.univ:Fs (Fn K.numVertices)).card:=by
  have h1:(q.image K.src).card≤3:=Y▸Finset.card_image_le;simp only[Finset.card_univ,Cz,hV];omega
 obtain⟨v,_,G⟩:=Finset.exists_mem_notMem_of_card_lt_card P
 have Q8:∀ d:Fn K.numEdges×Bool,K.src d=v->∃ f,K.leftFace d=some f:=by
  intro d hs
  cases ji:K.leftFace d with
  | some f=>exact⟨f,rfl⟩
  | none=>
   exfalso;apply G
   exact Finset.mem_image.mpr ⟨d,Finset.mem_filter.mpr ⟨Ay d,ji⟩,hs⟩
 obtain⟨d₀,Jr⟩:=K.src_surj v;let d₁:=K.rot d₀;let d₂:=K.rot d₁
 have j6:K.src d₁=v:=(K.rot_src d₀).trans Jr;have yE:K.src d₂=v:=(K.rot_src d₁).trans j6
 let Sv:=Finset.univ.filter (fun d:Fn K.numEdges×Bool=>K.src d=v);have U:Sv.card=3:=hC v
 have l:d₀≠d₁:=by
  intro qr
  have Q:∀ d∈Sv,d=d₀:=by
   intro d hd;have Gn:=K.rot_sameCycle d₀ d (Jr.trans (Finset.mem_filter.mp hd).2.symm)
   rcases Gn with⟨z,hz⟩
   have Qj:Function.IsFixedPt K.rot d₀:=qr.symm;rw[(Qj.perm_zpow z).eq] at hz;exact hz.symm
  have qk:Sv⊆{d₀}:=fun d hd=>Finset.mem_singleton.mpr (Q d hd)
  have:=Finset.card_le_card qk;simp at this;omega
 have o:d₁≠d₂:=fun h=>l (K.rot.injective h)
 have B:d₂≠d₀:=by
  intro qr
  have qk:Sv⊆{d₀,d₁}:=by
   intro d hd;obtain⟨z,hz⟩:=K.rot_sameCycle d₀ d (Jr.trans (Finset.mem_filter.mp hd).2.symm)
   have h2:∀ k:ℕ,(K.rot ^ k) d₀=d₀∨(K.rot ^ k) d₀=d₁:=by
    intro k;induction k with
    | zero=>exact El rfl
    | succ k ih=>
     rw[pow_succ',Equiv.Perm.mul_apply];rcases ih with h|h
     · rw[h];exact Em rfl
     · rw[h];exact El qr
   have fJ:d=d₀∨d=d₁:=by
    cases z with
    | ofNat k=>
     rw[Int.ofNat_eq_natCast,H0] at hz;rcases h2 k with h|h
     · exact El (hz.symm.trans h)
     · exact Em (hz.symm.trans h)
    | negSucc k=>
     have X0:K.rot.symm d₀=d₁∧K.rot.symm d₁=d₀:=
      ⟨(Equiv.symm_apply_eq K.rot).mpr qr.symm,(Equiv.symm_apply_eq K.rot).mpr rfl⟩
     have h2':∀ m:ℕ,(K.rot.symm ^ m) d₀=d₀∨(K.rot.symm ^ m) d₀=d₁:=by
      intro m;induction m with
      | zero=>exact El rfl
      | succ m ih=>
       rw[pow_succ',Equiv.Perm.mul_apply];rcases ih with h|h
       · exact Em (by rw[h];exact X0.1)
       · exact El (by rw[h];exact X0.2)
     rw[zpow_negSucc] at hz;change(K.rot.symm ^ (k+1)) d₀=d at hz
     rcases h2' (k+1) with h|h<;>[exact El (hz.symm.trans h);exact Em (hz.symm.trans h)]
   simp[fJ]
  have KN:=Finset.card_le_card qk;have H:({d₀,d₁}:Fs _).card≤2:=Finset.card_insert_le d₀ {d₁};omega
 have J:({d₀,d₁,d₂}:Fs _)=Sv:=by
  apply Finset.eq_of_subset_of_card_le
  · intro d hd;simp only[Be,Bd] at hd;simp only[Sv,Ax,Ay,true_and]
    rcases hd with rfl|rfl|rfl<;>assumption
  · rw[U,Cv (by simp[l,B.symm]),Finset.card_pair o]
 have O:K.rot d₂=d₀:=by
  have Qm:K.rot d₂∈({d₀,d₁,d₂}:Fs _):=by
   rw[J];exact Finset.mem_filter.mpr ⟨Ay _,(K.rot_src d₂).trans yE⟩
  simp only[Be,Bd] at Qm;rcases Qm with h|h|h
  · exact h
  · exact Ez (K.rot.injective h) B
  · exact Ez (K.rot.injective h) o.symm
 have C:∀ a b:Fn K.numEdges×Bool,K.src a=v->K.src b=v->a≠b->a.1≠b.1:=by
  intro⟨ea,ba⟩ ⟨eb,bb⟩ RG U4 W5 he
  dsimp only at he;subst he
  cases ba<;>cases bb
  · exact W5 rfl
  · exact hP.loop_free (ea,false) (RG.trans U4.symm)
  · exact hP.loop_free (ea,true) (RG.trans U4.symm)
  · exact W5 rfl
 obtain⟨f₀,hf₀⟩:=Q8 d₀ Jr;obtain⟨f₁,hf₁⟩:=Q8 d₁ j6;obtain⟨f₂,hf₂⟩:=Q8 d₂ yE
 have hlink:K.IsInteriorTrivalentLink v d₀ d₁ d₂:={
   degree_three:=hC v
   src₀:=Jr,rot₀:=rfl,rot₁:=rfl,rot₂:=O,edges_ne₀₁:=C d₀ d₁ Jr j6 l,edges_ne₁₂:=C d₁ d₂ j6 yE o
   edges_ne₂₀:=C d₂ d₀ yE Jr B
   bounded_distinct:=⟨f₀,f₁,f₂,
    fun h=>l (hW.closed_two_cells f₀ d₀ d₁ hf₀ (h▸hf₁) (Jr.trans j6.symm)),
    fun h=>o (hW.closed_two_cells f₁ d₁ d₂ hf₁ (h▸hf₂) (j6.trans yE.symm)),
    fun h=>B (hW.closed_two_cells f₂ d₂ d₀ hf₂ (h▸hf₀) (yE.trans Jr.symm)),
    hf₀,hf₁,hf₂⟩}
 obtain⟨⟨yO,hlb⟩,_⟩:=pTvB R hlink
 have h5:5≤trivalentMinRelatorLength (min (R.edgeLen d₀.1)
  (min (R.edgeLen d₁.1) (R.edgeLen d₂.1))):=by
  dsimp only[trivalentMinRelatorLength];split_ifs<;>omega
 omega
private def q0 (L : ℕ) (hL : 0 < L) (u : ℕ → FL 2) (Je : ∀ i, u (i + L) = u i)
 (JG : ∀ i < L, u (i + 1) ≠ freeLiteralInv (u i))
 (jy e₁ e₂ l jf je zj ze : ℕ)
 (Y5 : 0 < jy) (KT : 0 < e₁) (QH : 0 < e₂)
 (WV : 0 < l) (j6 : 0 < jf) (yE : 0 < je)
 (I : l + jy + jf = L) (Qa : jf + e₁ + je = L) (y8 : je + e₂ + l = L)
 (QG : zj < L) (ZI : 0 < ze) (QA : ze < L) (QB : ze ≠ zj)
 (WW : ∀ s < jf, u s = freeLiteralInv (u (zj + L - 1 - s)))
 (UC : ∀ s < l, u (zj + s) = u (ze + s))
 (UU : ∀ s < je, u (L - 1 - s) = u (ze + L - 1 - s))
 (jE : IsPrimitiveWord (fun i : ZM L => u i.val)) :
 Ai tDk:=
 have VP:NeZero L:=⟨Bv hL⟩
 have hu:zJ L u:=by
  refine⟨hL,Je,fun i=> ?_⟩
  have h1:u (i+1)=u (i%L+1):=by
   have Vq:∀ a k,u (a+L*k)=u a:=by
    intro a k;induction k with
    | zero=>simp
    | succ k ih=>rw[Nat.mul_succ,←Ee,Je,ih]
   conv_lhs=>rw[←Nat.mod_add_div i L]
   rw[show i%L+L*(i/L)+1=(i%L+1)+L*(i/L) by omega,Vq]
  have h0:u i=u (i%L):=by
   have Vq:∀ a k,u (a+L*k)=u a:=by
    intro a k;induction k with
    | zero=>simp
    | succ k ih=>rw[Nat.mul_succ,←Ee,Je,ih]
   conv_lhs=>rw[←Nat.mod_add_div i L]
   exact Vq (i%L) (i/L)
  rw[h1,h0];exact JG (i%L) (An i hL)
 let w:ZM L->FL 2:=fun i=>u i.val
 have j4:∀ k:ℕ,w (k:ZM L)=u k:=by intro k;dsimp only[w];rw[ZMod.val_natCast,qj hu]
 have r:∀ a b:ℕ,b<L->w ((a:ZM L)-1-(b:ZM L))=u (a+L-1-b):=by
  intro a b hb
  have ZN:((a+L-1-b:ℕ):ZM L)=(a:ZM L)-1-(b:ZM L):=by
   have h1:(a+L-1-b)+1+b=a+L:=by omega
   have h2:((a+L-1-b:ℕ):ZM L)+1+(b:ZM L)=(a:ZM L):=by
    have h3:=cA (Nat.cast (R:=ZM L)) h1;simpa[Nat.cast_add,(ZMod.natCast_self L)] using h3
   calc
    ((a+L-1-b:ℕ):ZM L)=((a+L-1-b:ℕ):ZM L)+1+(b:ZM L)-1-(b:ZM L):=by simp[sub_eq_add_neg,add_assoc]
    _ = (a:ZM L)-1-(b:ZM L):=by rw[h2]
  rw[←ZN,j4]
 have B:(L:ZM L)=0:=(ZMod.natCast_self L)
 let el:Fn tDk.numEdges->ℕ:=fun e=>if e.1=0 then jy else if e.1=1 then e₁ else if e.1=2 then e₂
  else if e.1=3 then l else if e.1=4 then jf else je
 let fo:Fn tDk.numFaces->Bool:=fun f=>if f.1=0 then true else if f.1=1 then true else false
 let ds:Fn tDk.numEdges×Bool->ZM L:=fun d=>match d.1.1,d.2 with
  | 3,true=>(zj:ZM L)| 0,false=>(zj:ZM L)+(l:ZM L)| 4,false=>(zj:ZM L)-(jf:ZM L)| 4,true=>0
  | 1,false=>(jf:ZM L)| 5,false=> -(je:ZM L)| 5,true=>(ze:ZM L)| 2,false=>(ze:ZM L)-(je:ZM L)
  | 3,false=>(ze:ZM L)+(l:ZM L)| _,_=>0
 have q:∀(m t:ℕ),t<m->((m-1-t:ℕ):ZM L)=(m:ZM L)-1-(t:ZM L):=by
  intro m t ht;have h1:(m-1-t)+1+t=m:=by omega
  have h2:((m-1-t:ℕ):ZM L)+1+(t:ZM L)=(m:ZM L):=by
   simpa[Nat.cast_add] using cA (Nat.cast (R:=ZM L)) h1
  calc
   ((m-1-t:ℕ):ZM L)=((m-1-t:ℕ):ZM L)+1+(t:ZM L)-1-(t:ZM L):=by simp[sub_eq_add_neg,add_assoc]
   _ = (m:ZM L)-1-(t:ZM L):=by rw[h2]
 {
  numGens:=2
  relLen:=L,relator:=w
  cycReduced:=⟨hL,fun i=>by
   have hi:((i.val:ℕ):ZM L)=i:=Bk i;rw[←hi,show(i.val:ZM L)+1=((i.val+1:ℕ):ZM L) by simp,j4,j4]
   exact hu.2.2 i.val⟩
  edgeLen:=el
  edgeLen_pos:=by
   rintro⟨e,he⟩
   rcases e with _|_|_|_|_|_|e<;>first|omega|assumption
  faceOrient:=fo,dartStart:=ds
  face_perimeter:=by
   rintro⟨f,hf⟩
   rw[show ∑ d∈Finset.univ.filter (fun d=>tDk.leftFace d=some ⟨f,hf⟩),el d.1=
    ((zc.qF0 qt (some ⟨f,hf⟩)).map (fun d=>el d.1)).sum from zc.qfs1 qt ⟨f,hf⟩ el]
   rcases f with _|_|_|f
   · change l+(jy+(jf+0))=L;omega
   · change jf+(e₁+(je+0))=L;omega
   · change je+(e₂+(l+0))=L;omega
   · change f+3<3 at hf;omega
  dartStart_faceNext:=by
   have G:(l:ZM L)+(jy:ZM L)= -(jf:ZM L):=by
    have h:(l:ZM L)+(jy:ZM L)+(jf:ZM L)=0:=by rw[←Eh,←Eh,I,B]
    calc
     (l:ZM L)+(jy:ZM L)=(l:ZM L)+(jy:ZM L)+(jf:ZM L)-(jf:ZM L):=by simp
     _= -(jf:ZM L):=by rw[h,zero_sub]
   have C:(jf:ZM L)+(e₁:ZM L)= -(je:ZM L):=by
    have h:(jf:ZM L)+(e₁:ZM L)+(je:ZM L)=0:=by rw[←Eh,←Eh,Qa,B]
    calc
     (jf:ZM L)+(e₁:ZM L)=(jf:ZM L)+(e₁:ZM L)+(je:ZM L)-(je:ZM L):=by simp
     _= -(je:ZM L):=by rw[h,zero_sub]
   have H : -((je:ZM L)+(e₂:ZM L))=(l:ZM L):=by
    have h:(je:ZM L)+(e₂:ZM L)+(l:ZM L)=0:=by rw[←Eh,←Eh,y8,B]
    calc
     -((je:ZM L)+(e₂:ZM L))=(je:ZM L)+(e₂:ZM L)+(l:ZM L)-
       ((je:ZM L)+(e₂:ZM L)):=by
       rw[h,zero_sub]
     _ = (l:ZM L):=add_sub_cancel_left _ _
   rintro⟨e,_|_⟩
   · revert e;refine JC _ ?_ ?_ ?_ ?_ ?_ ?_ <;>intro f ji
     · cases Au ji
       rw[show tDk.faceNext (0,false)=(4,false) from rfl]
       change(zj:ZM L)-(jf:ZM L)=(zj:ZM L)+(l:ZM L)+(jy:ZM L);rw[Ee,G,Ef]
     · cases Au ji
       rw[show tDk.faceNext (1,false)=(5,false) from rfl];change -(je:ZM L)=(jf:ZM L)+(e₁:ZM L)
       exact C.symm
     · cases Au ji
       rw[show tDk.faceNext (2,false)=(3,false) from rfl]
       change(ze:ZM L)+(l:ZM L)=(ze:ZM L)-(je:ZM L)-(e₂:ZM L);rw[sub_sub,Ef,H]
     · cases Au ji
       rw[show tDk.faceNext (3,false)=(5,true) from rfl];simp[fo,ds,el,Fin.isValue]
     · cases Au ji
       rw[show tDk.faceNext (4,false)=(3,true) from rfl];simp[fo,ds,el,Fin.isValue]
     · cases Au ji
       rw[show tDk.faceNext (5,false)=(4,true) from rfl];simp[fo,ds,el,Fin.isValue]
   · revert e;refine JC _ (fun _ h=>by cases h) (fun _ h=>by cases h)
      (fun _ h=>by cases h) ?_ ?_ ?_ <;>intro f ji
     · cases Au ji
       rw[show tDk.faceNext (3,true)=(0,false) from rfl];simp[fo,ds,el,Fin.isValue]
     · cases Au ji
       rw[show tDk.faceNext (4,true)=(1,false) from rfl];simp[fo,ds,el,Fin.isValue]
     · cases Au ji
       rw[show tDk.faceNext (5,true)=(2,false) from rfl];simp[fo,ds,el,Fin.isValue]
  shared_edge_label:=by
   intro e;revert e;refine JC _ (fun _ _ _ _ _ h=>by cases h)
    (fun _ _ _ _ _ h=>by cases h) (fun _ _ _ _ _ h=>by cases h) ?_ ?_ ?_ <;>
     intro f₀ f₁ t ht z2 zQ
   · cases Au z2;cases Au zQ
     change t<l at ht;set s:=l-1-t;have hs:s<l:=by omega
     have o:t=l-1-s:=by omega
     change w ((zj:ZM L)+(s:ZM L))=
      freeLiteralInv (freeLiteralInv (w ((ze:ZM L)+(l:ZM L)-1-(t:ZM L))))
     rw[zf]
     have VB:(ze:ZM L)+(l:ZM L)-1-(t:ZM L)=((ze+s:ℕ):ZM L):=by
      rw[o,q l s hs,Eh,show(ze:ZM L)+(l:ZM L)-1=(ze:ZM L)+((l:ZM L)-1) from add_sub_assoc _ _ _,
       add_sub_assoc,sub_sub_cancel]
     rw[VB,show(zj:ZM L)+(s:ZM L)=((zj+s:ℕ):ZM L) by simp,j4,j4];exact UC s hs
   · cases Au z2;cases Au zQ
     change t<jf at ht;set s:=jf-1-t;have hs:s<jf:=by omega
     have o:t=jf-1-s:=by omega
     change w (0+(s:ZM L))=freeLiteralInv (w ((zj:ZM L)-(jf:ZM L)+(t:ZM L)))
     have VB:(zj:ZM L)-(jf:ZM L)+(t:ZM L)=(zj:ZM L)-1-(s:ZM L):=by
      rw[o,q jf s hs];simp[sub_eq_add_neg,add_assoc]
     rw[Ey,VB,j4,r zj s (by omega)];exact WW s hs
   · cases Au z2;cases Au zQ
     change t<je at ht;set s:=je-1-t;have hs:s<je:=by omega
     have o:t=je-1-s:=by omega
     change freeLiteralInv (w ((ze:ZM L)-1-(s:ZM L)))=freeLiteralInv (w (-(je:ZM L)+(t:ZM L)))
     apply cA freeLiteralInv
     have VB : -(je:ZM L)+(t:ZM L)=(0:ZM L)-1-(s:ZM L):=by
      rw[o,q je s hs];simp[sub_eq_add_neg,add_assoc]
     rw[VB,r ze s (by omega),show(0:ZM L)-1-(s:ZM L)=((0:ℕ):ZM L)-1-(s:ZM L) by simp,
      r 0 s (by omega),Ey]
     exact(UU s hs).symm
  shared_edge_reduced:=by
   intro e f₀ f₁ t ht z2 zQ;apply zY jE
   revert f₀ f₁ t ht z2 zQ e
   refine JC _ (fun _ _ _ _ _ h=>by cases h) (fun _ _ _ _ _ h=>by cases h)
    (fun _ _ _ _ _ h=>by cases h) ?_ ?_ ?_ <;>intro f₀ f₁ t ht z2 zQ
   · cases Au z2;cases Au zQ
     change t<l at ht;set s:=l-1-t;have hs:s<l:=by omega
     have o:t=l-1-s:=by omega
     change(ze:ZM L)+(l:ZM L)-1-(t:ZM L)≠(zj:ZM L)+(s:ZM L)
     have VB:(ze:ZM L)+(l:ZM L)-1-(t:ZM L)=(ze:ZM L)+(s:ZM L):=by
      have h1:(l:ZM L)-1-((l-1-s:ℕ):ZM L)=(s:ZM L):=by rw[q l s hs,sub_sub_cancel]
      rw[o,show(ze:ZM L)+(l:ZM L)-1-((l-1-s:ℕ):ZM L)=(ze:ZM L)+((l:ZM L)-1-((l-1-s:ℕ):ZM L)) by
        simp[sub_eq_add_neg,add_assoc],h1]
     change _≠(zj:ZM L)+(s:ZM L);rw[VB];intro qr;have hp:(ze:ZM L)=(zj:ZM L):=add_right_cancel qr
     have hv:=cA ZMod.val hp;rw[Bi QA,Bi QG] at hv;exact QB hv
   · cases Au z2;cases Au zQ
     change t<jf at ht;set s:=jf-1-t;have hs:s<jf:=by omega
     have o:t=jf-1-s:=by omega
     change(zj:ZM L)-(jf:ZM L)+(t:ZM L)≠0+(s:ZM L);rw[Ey]
     have VB:(zj:ZM L)-(jf:ZM L)+(t:ZM L)=(zj:ZM L)-1-(s:ZM L):=by
      rw[o,q jf s hs];simp[sub_eq_add_neg,add_assoc]
     rw[VB];intro qr
     have j5:w (s:ZM L)=freeLiteralInv (w ((zj:ZM L)-1-(s:ZM L))):=by
      rw[j4,r zj s (by omega)];exact WW s hs
     rw[qr] at j5;exact qJ _ j5.symm
   · cases Au z2;cases Au zQ
     change t<je at ht;set s:=je-1-t;have hs:s<je:=by omega
     have o:t=je-1-s:=by omega
     change -(je:ZM L)+(t:ZM L)≠(ze:ZM L)-1-(s:ZM L)
     have VB : -(je:ZM L)+(t:ZM L)=(0:ZM L)-1-(s:ZM L):=by
      rw[o,q je s hs];simp[sub_eq_add_neg,add_assoc]
     change _≠(ze:ZM L)-1-(s:ZM L);rw[VB];intro qr
     have hp:(0:ZM L)=(ze:ZM L):=by
      have h1:=cA (fun x=>x+(s:ZM L)+1) qr;simpa[sub_eq_add_neg,add_assoc] using h1
     have hv:=cA ZMod.val hp;rw[(@ZMod.val_zero L),Bi QA] at hv
     omega}
private abbrev qp :FL 2:= (0,true)
private abbrev qZ :FL 2:= (0,false)
private abbrev qf :FL 2:= (1,true)
private abbrev yL :FL 2:= (1,false)
private lemma Y4 :∃ R:Ai tDk,
 R.numGens=2∧IsPrimitiveWord R.relator∧R.relLen=trivalentMinRelatorLength 1∧
  R.edgeLen 3=1∧R.edgeLen 4=1∧R.edgeLen 5=1:=
 let u:ℕ->FL 2:=fun i=>match i%5 with
  | 0=>qp|1=>qf|2=>qZ|3=>qZ|_=>yL
 let w:ZM 5->FL 2:=fun i=>u i.val;let el:Fn tDk.numEdges->ℕ:=fun e=>if e.1<3 then 3 else 1
 let ds:Fn 6×Bool->ZM 5:=fun d=>match d.1.1,d.2 with
  | 3,true=>0|0,false=>1|4,false=>4| 4,true=>1|1,false=>2|5,false=>0
  | 5,true=>3|2,false=>4|3,false=>2| _,_=>0
 have jE:IsPrimitiveWord w:=by
  refine zW (by omega) w qZ 2 2 ?_ ?_
  · intro t ht;rcases t with _|_|t<;>first|omega|rfl
  · intro⟨j,hj⟩ hrun
    have h0:=hrun 0 (by omega);have h1:=hrun 1 (by omega)
    rcases j with _|_|_|_|_|j<;>first
      | exact fx rfl
      | (change j+5<5 at hj;omega)|exact Bool.noConfusion (cA Prod.snd h0)
      | exact(Bo (cA (fun x=>x.1.1) h0)).elim| exact(Bo (cA (fun x=>x.1.1) h1)).elim
 ⟨{
  numGens:=2
  relLen:=5,relator:=w
  cycReduced:=⟨by omega,by
   rintro⟨j,hj⟩
   rcases j with _|_|_|_|_|j<;>first|(change _<5 at hj;omega)|
    (intro h;
     first
      | exact Ez (cA (fun z=>z.1.1) h) (fun hx=>by first|exact Bn hx|exact Bo hx)
      | exact Bool.noConfusion (cA Prod.snd h))⟩
  edgeLen:=el
  edgeLen_pos:=fun e=>by dsimp only[el];split_ifs<;>omega
  faceOrient:=fun _=>true,dartStart:=ds
  face_perimeter:=by
   rintro⟨f,hf⟩
   rw[show ∑ d∈Finset.univ.filter (fun d=>tDk.leftFace d=some ⟨f,hf⟩),el d.1=
    ((zc.qF0 qt (some ⟨f,hf⟩)).map (fun d=>el d.1)).sum from zc.qfs1 qt ⟨f,hf⟩ el]
   rcases f with _|_|_|f<;>rfl
  dartStart_faceNext:=by
   rintro⟨e,_|_⟩<;>(revert e;apply JC<;>intro f ji<;>(dsimp[tDk,zc.qtd,qt] at ji;cases ji<;>
     (dsimp[ds,el,tDk,zc.qtd,qt];rfl)))
  shared_edge_label:=by
   rintro⟨_|_|_|_|_|_|e,he⟩ f₀ f₁ t ht z2 zQ<;>first|(change _+6<6 at he;omega) |
     (dsimp[tDk,zc.qtd,qt] at z2 zQ;
      cases zQ<;>(cases z2;rw[show t=0 by dsimp[el] at ht;omega];rfl))
  shared_edge_reduced:=by
   rintro⟨_|_|_|_|_|_|e,he⟩ f₀ f₁ t ht z2 zQ<;>first|(change _+6<6 at he;omega) |
     (dsimp[tDk,zc.qtd,qt] at z2 zQ;
      cases zQ<;>(cases z2;rw[show t=0 by dsimp[el] at ht;omega];exact zY jE (fun h=>
        Ez (cA ZMod.val h) (by dsimp[dartRelatorSlot,ds,el];intro hx;cases hx))))},
  rfl,jE,rfl,rfl,rfl,rfl⟩
private lemma pTvS (m : ℕ) (hm : 1 ≤ m) : ∃(R:Ai tDk), R.numGens=2∧IsPrimitiveWord R.relator∧
   R.relLen=trivalentMinRelatorLength m∧
   R.edgeLen 3=m∧R.edgeLen 4=m∧R.edgeLen 5=m:=by
 by_cases yO:m=1
 · subst yO;exact Y4
 · by_cases VC:m=2
   · subst VC
     let u:ℕ->FL 2:=fun i=>match i%8 with
      | 0=>qp|1=>qf|2=>qp|3=>yL| 4=>qZ|5=>qf|6=>qp|_=>qp
     have jE:IsPrimitiveWord (fun i:ZM 8=>u i.val):=by
      refine zW (by omega) (fun i:ZM 8=>u i.val) qp 6 3 ?_ ?_
      · intro t ht;rcases t with _|_|_|t<;>first|omega|rfl
      · rintro⟨j,hj⟩ hrun
        have h0:=hrun 0 (by omega);have h1:=hrun 1 (by omega);have h2:=hrun 2 (by omega)
        rcases j with _|_|_|_|_|_|_|_|j<;>first
          | exact fx rfl
          | (change j+8<8 at hj;omega)|exact Bool.noConfusion (cA Prod.snd h0)
          | exact(Bo (cA (fun x=>x.1.1) h0)).elim
          | exact(Bo (cA (fun x=>x.1.1) h1)).elim
          | exact(Bo (cA (fun x=>x.1.1) h2)).elim
     let R:=q0 8 (by omega) u (fun i=>by simp[u,Nat.add_mod_right])
       (fun i hi=>by
        rcases i with _|_|_|_|_|_|_|_|i<;>first|(change _<8 at hi;omega)|
       (intro h;
        first
         | exact Ez (cA (fun z=>z.1.1) h) (fun hx=>by first|exact Bn hx|exact Bo hx)
         | exact Bool.noConfusion (cA Prod.snd h)))
       4 4 4 2 2 2 5 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
       (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
       (fun s hs=>by rcases s with _|_|s<;>first|rfl|omega)
       (fun s hs=>by rcases s with _|_|s<;>first|rfl|omega)
       (fun s hs=>by rcases s with _|_|s<;>first|rfl|omega)
       jE
     exact⟨R,rfl,jE,rfl,by simp[R,q0]⟩
   · by_cases RP:m=3
     · subst RP
       let u:ℕ->FL 2:=fun i=>match i%11 with
        | 0=>qp|1=>qf|2=>qZ|3=>qf|4=>qp|5=>yL| 6=>qZ|7=>qZ|8=>qf|9=>qp|_=>qf
       have jE:IsPrimitiveWord (fun i:ZM 11=>u i.val):=by
        refine zW (by omega) (fun i:ZM 11=>u i.val) qZ 6 2 ?_ ?_
        · intro t ht;rcases t with _|_|t<;>first|omega|rfl
        · rintro⟨j,hj⟩ hrun;have h0:=hrun 0 (by omega);have h1:=hrun 1 (by omega);change j<11 at hj
          rcases j with _|_|_|_|_|_|_|_|_|_|_|j<;>first
            | omega
            | exact fx rfl
            | exact Ez (cA Prod.snd h0) Bool.noConfusion
            | exact Ez (cA Prod.snd h1) Bool.noConfusion
            | exact(Bo (cA (fun x=>x.1.1) h0)).elim
       let R:=q0 11 (by omega) u (fun i=>by simp[u,Nat.add_mod_right])
         (fun i hi=>by
          rcases i with _|_|_|_|_|_|_|_|_|_|_|i<;>first|omega|
        (intro h;
         first
          | exact Ez (cA (fun z=>z.1.1) h) (fun hx=>by first|exact Bn hx|exact Bo hx)
          | exact Bool.noConfusion (cA Prod.snd h)))
         5 5 5 3 3 3 7 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
         (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
         (fun s hs=>by rcases s with _|_|_|s<;>first|rfl|omega)
         (fun s hs=>by rcases s with _|_|_|s<;>first|rfl|omega)
         (fun s hs=>by rcases s with _|_|_|s<;>first|rfl|omega)
         jE
       exact⟨R,rfl,jE,rfl,by simp[R,q0]⟩
     · have GF:4≤m:=by omega
       let L:ℕ:=3*m+3;have hL:0<L:=by omega
       have VP:NeZero L:=⟨Bv hL⟩
       let u0:ℕ->FL 2:=fun r=>if r=0 then qp else if r=1 then qf else if r≤m then qp
        else if r=m+1 then qf
        else if r≤2*m-1 then qZ
        else if r=2*m then yL
        else if r=2*m+1 then qZ
        else if r=2*m+2 then qf
        else qp
       let u:ℕ->FL 2:=fun i=>u0 (i%L)
       have q:∀ r<L,u r=u0 r:=fun r hr=>by
        dsimp only[u];rw[Ao hr]
       have l:∀ r<L,u0 r=qp↔r=0∨(2≤r∧r≤m)∨2*m+3≤r:=by
        intro r hr;dsimp only[u0]
        split_ifs<;>simp[qp,qZ,qf,yL]<;>omega
       have jE:IsPrimitiveWord (fun i:ZM L=>u i.val):=by
        let w:ZM L->FL 2:=fun i=>u i.val
        have j4:∀ k:ℕ,w (k:ZM L)=u0 (k%L):=by intro k;simp[w,u,ZMod.val_natCast]
        refine zW hL w qp ((2*m+3:ℕ):ZM L) (m+1) ?_ ?_
        · intro t ht;rw[←Eh,j4]
          by_cases RS:t<m
          · rw[Ao (show 2*m+3+t<L by omega),l _ (by omega)];omega
          · have Kq:2*m+3+t=L:=by omega
            rw[Kq,A3,l 0 hL];exact El rfl
        · intro j hrun;have XA:j.val<L:=j.val_lt
          have o:∀ t<m+1,u0 ((j.val+t)%L)=qp:=by intro t ht;have h:=hrun t ht;rwa[←Bk j,←Eh,j4] at h
          have Uy:j.val=2*m+3:=by
           by_contra jo
           by_cases Rx:j.val≤1
           · have h:=(l _ (An _ hL)).mp (o (1-j.val) (by omega))
             rw[Ao (show j.val+(1-j.val)<L by omega)] at h;omega
           · by_cases dO:j.val≤m+1
             · have h:=(l _ (An _ hL)).mp (o (m+1-j.val) (by omega))
               rw[Ao (show j.val+(m+1-j.val)<L by omega)] at h;omega
             · by_cases dI:j.val≤2*m+2
               · have h:=(l _ (An _ hL)).mp (o 0 (by omega));rw[Ex,Ao XA] at h;omega
               · have ht:L+1-j.val<m+1:=by dsimp only[L] at XA ⊢;omega
                 have h:=(l _ (An _ hL)).mp (o (L+1-j.val) ht)
                 have Ug:(j.val+(L+1-j.val))%L=1:=by
                  rw[show j.val+(L+1-j.val)=1+L by omega,Ap,Ao (by omega)]
                 rw[Ug] at h;omega
          rw[←Bk j,Uy]
       have JG:∀ i<L,u (i+1)≠freeLiteralInv (u i):=by
        intro i hi;rw[q i hi]
        by_cases bm:i+1<L
        · rw[q (i+1) bm]
          have VJ:∀ a b:FL 2,(a.1.1≠b.1.1∨a.2=b.2)->a≠freeLiteralInv b:=by
           rintro a b (h1|h2) h
           · exact h1 (cA (fun z=>z.1.1) h)
           · have e:a.2=!b.2:=cA Prod.snd h;rw[h2] at e;revert e;cases b.2<;>intro e<;>cases e
          apply VJ
          have hv:∀ x:ℕ,u0 x=if x=0 then qp else if x=1 then qf else if x≤m then qp
           else if x=m+1 then qf else if x≤2*m-1 then qZ
           else if x=2*m then yL else if x=2*m+1 then qZ
           else if x=2*m+2 then qf else qp:=fun _=>rfl
          have Xb:(0:ℕ)≠1:=Bn;have WF:(1:ℕ)≠0:=Bo;rw[hv (i+1),hv i]
          by_cases c:i=0;· rw[Ea (by omega),Eb (by omega),Eb c];exact El WF
          by_cases c1:i=1;· rw[Ea (by omega),Ea (by omega),Eb (by omega),Ea c,Eb c1];exact El Xb
          by_cases c2:i<m
          · rw[Ea (by omega),Ea (by omega),Eb (by omega),Ea c,Ea c1,
              Eb (by omega)];exact Em rfl
          by_cases c3:i=m
          · rw[Ea (by omega),Ea (by omega),Ea (by omega),Eb (by omega),Ea c,Ea c1,
              Eb (by omega)];exact El WF
          by_cases c4:i=m+1
          · rw[Ea (by omega),Ea (by omega),Ea (by omega),Ea (by omega),
              Eb (by omega),Ea c,Ea c1,Ea (by omega),Eb c4];exact El Xb
          by_cases c5:i<2*m-1
          · rw[Ea (by omega),Ea (by omega),Ea (by omega),Ea (by omega),
              Eb (by omega),Ea c,Ea c1,Ea (by omega),Ea c4,Eb (by omega)];exact Em rfl
          by_cases c6:i=2*m-1
          · rw[Ea (by omega),Ea (by omega),Ea (by omega),Ea (by omega),
              Ea (by omega),Eb (by omega),Ea c,Ea c1,Ea (by omega),Ea c4,Eb (by omega)];exact El WF
          by_cases c7:i=2*m
          · rw[Ea (by omega),Ea (by omega),Ea (by omega),Ea (by omega),
             Ea (by omega),Ea (by omega),Eb (by omega),Ea c,Ea c1,Ea (by omega),Ea c4,Ea (by omega),
             Eb c7];exact El Xb
          by_cases c8:i=2*m+1
          · rw[Ea (by omega),Ea (by omega),Ea (by omega),Ea (by omega),
             Ea (by omega),Ea (by omega),Ea (by omega),Eb (by omega),Ea c,Ea c1,Ea (by omega),Ea c4,
             Ea (by omega),Ea c7,Eb c8];exact El WF
          by_cases c9:i=2*m+2
          · rw[Ea (by omega),Ea (by omega),Ea (by omega),Ea (by omega),
             Ea (by omega),Ea (by omega),Ea (by omega),Ea (by omega),Ea c,Ea c1,Ea (by omega),Ea c4,
             Ea (by omega),Ea c7,Ea c8,Eb c9];exact El Xb
          rw[Ea (by omega),Ea (by omega),Ea (by omega),Ea (by omega),Ea (by omega),Ea (by omega),
           Ea (by omega),Ea (by omega),Ea c,Ea c1,Ea (by omega),Ea c4,Ea (by omega),Ea c7,Ea c8,
            Ea c9];exact Em rfl
        · have B:i+1=L:=by omega
          have d8:u (i+1)=qp:=by simp[u,B,u0]
          have fh:u0 i=qp:=(l i hi).mpr (by dsimp only[L] at B;omega)
          rw[d8,fh];simp[qp,freeLiteralInv]
       let R:=q0 L hL u (fun i=>by simp[u,Nat.add_mod_right]) JG (m+3) (m+3) (m+3) m m m (2*m+2) 1
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun s hs=>by
          have Ze:(2*m+2+L-1-s)%L=2*m+1-s:=by
           rw[show 2*m+2+L-1-s=(2*m+1-s)+L by omega,Ap,Ao (by omega)]
          change u0 (s%L)=freeLiteralInv (u0 ((2*m+2+L-1-s)%L));rw[Ao (show s<L by omega),Ze]
          have C:u0 s=if s=1 then qf else qp:=by
           dsimp only[u0]
           by_cases h0:s=0;· rw[Eb h0,Ea (by omega)]
           by_cases h1:s=1;· rw[Ea h0,Eb h1,Eb h1]
           rw[Ea h0,Ea h1,Eb (by omega),Ea h1]
          have G:u0 (2*m+1-s)=if s=1 then yL else qZ:=by
           dsimp only[u0];rw[Ea (by omega),Ea (by omega),Ea (by omega),Ea (by omega)]
           by_cases h0:s=0
           · rw[Ea (by omega),Ea (by omega),Eb (by omega),Ea (by omega)]
           by_cases h1:s=1
           · rw[Ea (by omega),Eb (by omega),Eb h1]
           rw[Eb (by omega),Ea h1]
          rw[C,G];split_ifs<;>rfl)
        (fun s hs=>by
          change u0 ((2*m+2+s)%L)=u0 ((1+s)%L)
          rw[Ao (show 2*m+2+s<L by omega),Ao (show 1+s<L by omega)]
          by_cases h0:s=0
          · subst h0;dsimp only[u0]
            rw[Ea (by omega),Ea (by omega),Ea (by omega),Ea (by omega),
              Ea (by omega),Ea (by omega),Ea (by omega),Eb rfl,
              Ea (by omega),Eb rfl]
          · rw[(l (2*m+2+s) (by omega)).mpr (by omega),(l (1+s) (by omega)).mpr (by omega)])
        (fun s hs=>by
          change u0 ((L-1-s)%L)=u0 ((1+L-1-s)%L);rw[Ao (show L-1-s<L by omega)]
          by_cases bA:s=0
          · subst bA;have Wv:(1+L-1-0)%L=0:=by simp
            rw[Wv,Nat.sub_zero,(l (L-1) (by omega)).mpr (by dsimp only[L];omega),
              (l 0 hL).mpr (El rfl)]
          · rw[Ao (show 1+L-1-s<L by omega),(l (L-1-s) (by omega)).mpr (by dsimp only[L];omega),
             (l (1+L-1-s) (by omega)).mpr (by dsimp only[L];omega)])
        jE
       have Kv:trivalentMinRelatorLength m=L:=by
        dsimp only[trivalentMinRelatorLength,L];rw[Ea (by omega)]
       exact⟨R,rfl,jE,Kv.symm,rfl,rfl,rfl⟩
private lemma pTvM (k : ℕ) (hk : 1 ≤ k) : ∃(R:Ai tDk), R.numGens=2∧IsPrimitiveWord R.relator∧
   R.relLen=4*k+5∧
   R.edgeLen 3=2*k+1∧R.edgeLen 4=k∧R.edgeLen 5=2*k+3∧
   4*(R.edgeLen 3+R.edgeLen 4+R.edgeLen 5)=5*R.relLen-9∧
   (2≤k->R.relLen<R.edgeLen 3+R.edgeLen 4+R.edgeLen 5):=by
 let L:ℕ:=4*k+5;have hL:0<L:=by omega
 have VP:NeZero L:=⟨Bv hL⟩
 let u0:ℕ->FL 2:=fun r=>if r<k then qp else if r=k then qf else if r≤2*k then qZ
  else if r≤2*k+2 then qf
  else if r≤3*k+2 then qp
  else if r=3*k+3 then qf
  else if r≤4*k+3 then qZ
  else qf
 let u:ℕ->FL 2:=fun i=>u0 (i%L)
 have l:∀ r<L,u0 r=qf↔r=k∨r=2*k+1∨r=2*k+2∨r=3*k+3∨r=4*k+4:=by
  intro r hr;dsimp only[u0]
  split_ifs<;>simp[qp,qZ,qf]<;>omega
 have jE:IsPrimitiveWord (fun i:ZM L=>u i.val):=by
  let w:ZM L->FL 2:=fun i=>u i.val
  have j4:∀ t:ℕ,w (t:ZM L)=u0 (t%L):=fun t=>by
   simp[w,u,ZMod.val_natCast]
  refine zW hL w qf ((2*k+1:ℕ):ZM L) 2 ?_ ?_
  · intro t ht;rw[←Eh,j4,Ao (show 2*k+1+t<L by omega),l _ (by omega)];omega
  · intro j hrun;have XA:j.val<L:=j.val_lt
    have h0:u0 (j.val%L)=qf:=by have h:=hrun 0 (by omega);rwa[←Bk j,←Eh,Ex,j4] at h
    have h1:u0 ((j.val+1)%L)=qf:=by have h:=hrun 1 (by omega);rwa[←Bk j,←Eh,j4] at h
    rw[Ao XA,l j.val XA] at h0
    have Uy:j.val=2*k+1:=by
     rcases h0 with h|h|h|h|h
     · rw[h,Ao (by omega),l _ (by omega)] at h1;omega
     · exact h
     · rw[h,Ao (by omega),l _ (by omega)] at h1;omega
     · rw[h,Ao (by omega),l _ (by omega)] at h1;omega
     · have Wv:(j.val+1)%L=0:=by
        rw[show j.val+1=L by dsimp only[L];omega,A3]
       rw[Wv,l 0 hL] at h1;omega
    rw[←Bk j,Uy]
 have JG:∀ i<L,u (i+1)≠freeLiteralInv (u i):=by
  intro i hi;change u0 ((i+1)%L)≠freeLiteralInv (u0 (i%L));rw[Ao hi]
  by_cases bm:i+1<L
  · rw[Ao bm]
    have VJ:∀ a b:FL 2,(a.1.1≠b.1.1∨a.2=b.2)->a≠freeLiteralInv b:=by
     rintro a b (h1|h2) h
     · exact h1 (cA (fun z=>z.1.1) h)
     · have e:a.2=!b.2:=cA Prod.snd h;rw[h2] at e;revert e;cases b.2<;>intro e<;>cases e
    have Xb:(0:ℕ)≠1:=Bn;have WF:(1:ℕ)≠0:=Bo;apply VJ;dsimp only[u0]
    by_cases c1:i+1<k;· rw[Eb c1,Eb (by omega)];exact Em rfl
    by_cases c2:i+1=k;· rw[Ea c1,Eb c2,Eb (by omega)];exact El WF
    by_cases c3:i=k;· rw[Ea c1,Ea c2,Eb (by omega),Ea (by omega),Eb c3];exact El Xb
    by_cases c4:i+1≤2*k;· rw[Ea c1,Ea c2,Eb c4,Ea (by omega),Ea c3,Eb (by omega)];exact Em rfl
    by_cases c5:i+1≤2*k+2
    · rw[Ea c1,Ea c2,Ea c4,Eb c5,Ea (by omega),Ea c3]
      by_cases B:i≤2*k
      · rw[Eb B];exact El WF
      · rw[Ea B,Eb (by omega)];exact Em rfl
    by_cases c6:i=2*k+2
    · rw[Ea c1,Ea c2,Ea c4,Ea c5,Eb (by omega),Ea (by omega),Ea c3,
        Ea (by omega),Eb (by omega)];exact El Xb
    by_cases c7:i+1≤3*k+2
    · rw[Ea c1,Ea c2,Ea c4,Ea c5,Eb c7,Ea (by omega),Ea c3,Ea (by omega),
        Ea (by omega),Eb (by omega)];exact Em rfl
    by_cases c8:i+1=3*k+3
    · rw[Ea c1,Ea c2,Ea c4,Ea c5,Ea c7,Eb c8,Ea (by omega),Ea c3,
        Ea (by omega),Ea (by omega),Eb (by omega)];exact El WF
    by_cases c9:i=3*k+3
    · rw[Ea c1,Ea c2,Ea c4,Ea c5,Ea c7,Ea c8,Eb (by omega),Ea (by omega),Ea c3,
        Ea (by omega),Ea (by omega),Ea (by omega),Eb c9];exact El Xb
    by_cases q:i+1≤4*k+3
    · rw[Ea c1,Ea c2,Ea c4,Ea c5,Ea c7,Ea c8,Eb q,Ea (by omega),Ea c3,
        Ea (by omega),Ea (by omega),Ea (by omega),Ea c9,Eb (by omega)];exact Em rfl
    rw[Ea c1,Ea c2,Ea c4,Ea c5,Ea c7,Ea c8,Ea q,Ea (by omega),Ea c3,Ea (by omega),Ea (by omega),
     Ea (by omega),Ea c9,Eb (by omega)];exact El WF
  · have Wv:(i+1)%L=0:=by rw[show i+1=L by omega,A3]
    rw[Wv]
    have VJ:∀ a b:FL 2,(a.1.1≠b.1.1∨a.2=b.2)->a≠freeLiteralInv b:=by
     rintro a b (h1|h2) h
     · exact h1 (cA (fun z=>z.1.1) h)
     · have e:a.2=!b.2:=cA Prod.snd h;rw[h2] at e;revert e;cases b.2<;>intro e<;>cases e
    apply VJ
    have h0:u0 0=qp:=by dsimp only[u0];rw[Eb (by omega)]
    have hl:u0 i=qf:=by
      dsimp only[u0]
      rw[Ea (by omega),Ea (by omega),Ea (by omega),Ea (by omega),
        Ea (by omega),Ea (by omega),Ea (by omega)]
    rw[h0,hl];exact El Bn
 have o:∀ t≤2*k+1,u0 (t+(2*k+3))=u0 t:=by
  intro t ht;dsimp only[u0]
  by_cases c1:t<k
  · rw[Ea (by omega),Ea (by omega),Ea (by omega),Ea (by omega),Eb (by omega),Eb c1]
  by_cases c2:t=k
  · rw[Ea (by omega),Ea (by omega),Ea (by omega),Ea (by omega),
     Ea (by omega),Eb (by omega),Ea c1,Eb c2]
  by_cases c3:t≤2*k
  · rw[Ea (by omega),Ea (by omega),Ea (by omega),Ea (by omega),
     Ea (by omega),Ea (by omega),Eb (by omega),Ea c1,Ea c2,Eb c3]
  · rw[Ea (by omega),Ea (by omega),Ea (by omega),Ea (by omega),
     Ea (by omega),Ea (by omega),Ea (by omega),
     Ea c1,Ea c2,Ea c3,Eb (by omega)]
 let R:=q0 L hL u (fun i=>by simp[u,Nat.add_mod_right]) JG
  (k+4) (k+2) 1 (2*k+1) k (2*k+3) (4*k+4) (2*k+2)
  (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  (fun s hs=>by
    change u0 (s%L)=freeLiteralInv (u0 ((4*k+4+L-1-s)%L))
    have Ze:(4*k+4+L-1-s)%L=4*k+3-s:=by rw[show 4*k+4+L-1-s=(4*k+3-s)+L by omega,Ap,Ao (by omega)]
    rw[Ao (show s<L by omega),Ze];dsimp only[u0]
    rw[Eb hs,Ea (by omega),Ea (by omega),Ea (by omega),
      Ea (by omega),Ea (by omega),Ea (by omega),Eb (by omega)];rfl)
  (fun s hs=>by
    change u0 ((4*k+4+s)%L)=u0 ((2*k+2+s)%L);rw[Ao (show 2*k+2+s<L by omega)]
    by_cases bA:s=0
    · subst bA;rw[Ex,Ex,Ao (show 4*k+4<L by omega),
       (l _ (by omega)).mpr (by omega),(l _ (by omega)).mpr (by omega)]
    · have Ze:(4*k+4+s)%L=s-1:=by
       rw[show 4*k+4+s=(s-1)+L by dsimp only[L];omega,Ap,Ao (by omega)]
      rw[Ze,show 2*k+2+s=(s-1)+(2*k+3) by omega,o (s-1) (by omega)])
  (fun s hs=>by
    change u0 ((L-1-s)%L)=u0 ((2*k+2+L-1-s)%L);rw[Ao (show L-1-s<L by omega)]
    by_cases VB:s≤2*k+1
    · have Ze:(2*k+2+L-1-s)%L=2*k+1-s:=by
       rw[show 2*k+2+L-1-s=(2*k+1-s)+L by omega,Ap,Ao (by omega)]
      rw[Ze,show L-1-s=(2*k+1-s)+(2*k+3) by dsimp only[L];omega,o (2*k+1-s) (by omega)]
    · have Ss:s=2*k+2:=by omega
      subst Ss
      rw[Ao (show 2*k+2+L-1-(2*k+2)<L by omega),(l _ (by omega)).mpr (by dsimp only[L];omega),
       (l _ (by omega)).mpr (by dsimp only[L];omega)])
  jE
 exact⟨R,rfl,jE,rfl,rfl,rfl,rfl,by change 4*((2*k+1)+k+(2*k+3))=5*(4*k+5)-9;omega,
  fun C=>by change 4*k+5<(2*k+1)+k+(2*k+3);omega⟩
private lemma Qf {a b : ℕ} (W5 : a < b) (h : b - a = 0) :False:=by omega
private lemma Yh {k b : ℕ} (W5 : k + 3 < b) (h : b - 3 = 0) :False:=by omega
private lemma Yo {k b : ℕ} (W5 : k + 9 < b) (h : b - 9 = 0) :False:=by omega
private def Q4 :Ls ℕ->Bool
 | []=>true| a ::l=>(l.all fun b=>!(a==b)) && Q4 l
private lemma jp :∀{l:Ls ℕ},Q4 l=true->l.Nodup
 | [],_=>List.Pairwise.nil
 | a ::l,h=>by
  simp only[Q4,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true',beq_eq_false_iff_ne] at h
  exact List.Pairwise.cons (fun b hb=>h.1 b hb) (jp h.2)
private lemma z4 {n : ℕ} {KH Ki : Ls (Fn n)}
 (h : (KH.all fun a => Ki.all fun b => !(a.1 == b.1)) = true) :KH.Disjoint Ki:=by
 intro x QK Qt;simp only[List.all_eq_true,Bool.not_eq_true',beq_eq_false_iff_ne] at h
 exact h x QK x Qt rfl
private lemma JZ {P : Fn 13 → Prop}
 (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6)
 (h7 : P 7) (h8 : P 8) (h9 : P 9) (WF : P 10) (SK : P 11) (Xt : P 12) :
 ∀ x:Fn 13,P x:=fun⟨k,hk⟩=>by
 rcases k with _|_|_|_|_|_|_|_|_|_|_|_|_|_<;>first|assumption|(change _+13<13 at hk;omega)
private lemma j2 {P : Fn 24 → Prop}
 (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5)
 (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) (WF : P 10) (SK : P 11)
 (Xt : P 12) (b6 : P 13) (b0 : P 14) (f4 : P 15) (b9 : P 16) (RF : P 17)
 (dg : P 18) (b1 : P 19) (Rz : P 20) (dC : P 21) (fC : P 22) (d4 : P 23) :
 ∀ x:Fn 24,P x:=fun⟨k,hk⟩=>by
 rcases k with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_<;>
  first|assumption|(change _+24<24 at hk;omega)
private lemma jZ {P : Fn 36 → Prop}
 (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5)
 (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) (WF : P 10) (SK : P 11)
 (Xt : P 12) (b6 : P 13) (b0 : P 14) (f4 : P 15) (b9 : P 16) (RF : P 17)
 (dg : P 18) (b1 : P 19) (Rz : P 20) (dC : P 21) (fC : P 22) (d4 : P 23)
 (C : P 24) (q : P 25) (B : P 26) (l : P 27) (r : P 28) (o : P 29)
 (gP : P 30) (gj : P 31) (gA : P 32) (gC : P 33) (H : P 34) (G : P 35) :
 ∀ x:Fn 36,P x:=fun⟨k,hk⟩=>by
 rcases k with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_<;>
  first|assumption|(change _+36<36 at hk;omega)
private def Xz (e : ℕ) :Fn 24×Fn 24:=
 match e with
 | 0=>(0,1)|1=>(1,2)|2=>(2,0)|3=>(0,3)|4=>(1,6)|5=>(2,9)
 | 6=>(4,14)|7=>(12,8)|8=>(7,17)|9=>(15,11)|10=>(10,20)|11=>(18,5)
 | 12=>(13,21)|13=>(16,22)|14=>(19,23)|15=>(3,5)|16=>(5,4)|17=>(4,3)
 | 18=>(6,8)|19=>(8,7)|20=>(7,6)|21=>(9,11)|22=>(11,10)|23=>(10,9)
 | 24=>(12,14)|25=>(14,13)|26=>(13,12)|27=>(15,17)|28=>(17,16)
 | 29=>(16,15)|30=>(18,20)|31=>(20,19)|32=>(19,18)|33=>(21,23)| 34=>(23,22)|_=>(22,21)
private def qR (d : Fn 36 × Bool) :Fn 24:=
 if d.2 then(Xz d.1.1).2 else(Xz d.1.1).1
private def Jl (e : ℕ) (b : Bool) :Op (Fn 13):=
 match e,b with
 | 0,false=>some 7|0,true=>none|1,false=>some 8|1,true=>none
 | 2,false=>some 9|2,true=>none|3,false=>some 9|3,true=>some 7
 | 4,false=>some 7|4,true=>some 8|5,false=>some 8|5,true=>some 9
 | 6,false=>some 12|6,true=>some 7|7,false=>some 10|7,true=>some 7
 | 8,false=>some 10|8,true=>some 8|9,false=>some 11|9,true=>some 8
 | 10,false=>some 11|10,true=>some 9|11,false=>some 12|11,true=>some 9
 | 12,false=>some 12|12,true=>some 10|13,false=>some 10|13,true=>some 11
 | 14,false=>some 11|14,true=>some 12|15,false=>some 9|15,true=>some 0
 | 16,false=>some 12|16,true=>some 0|17,false=>some 7|17,true=>some 0
 | 18,false=>some 7|18,true=>some 1|19,false=>some 10|19,true=>some 1
 | 20,false=>some 8|20,true=>some 1|21,false=>some 8|21,true=>some 2
 | 22,false=>some 11|22,true=>some 2|23,false=>some 9|23,true=>some 2
 | 24,false=>some 7|24,true=>some 3|25,false=>some 12|25,true=>some 3
 | 26,false=>some 10|26,true=>some 3|27,false=>some 8|27,true=>some 4
 | 28,false=>some 10|28,true=>some 4|29,false=>some 11|29,true=>some 4
 | 30,false=>some 9|30,true=>some 5|31,false=>some 11|31,true=>some 5
 | 32,false=>some 12|32,true=>some 5|33,false=>some 12|33,true=>some 6
 | 34,false=>some 11|34,true=>some 6|_,false=>some 10|_,true=>some 6
private def QX (o : Op (Fn 13)) :Ls (Fn 36×Bool):=
 match o with
 | none=>[(2,true),(1,true),(0,true)]
 | some f=>
  match f.1 with
  | 0=>[(17,true),(16,true),(15,true)]| 1=>[(20,true),(19,true),(18,true)]
  | 2=>[(23,true),(22,true),(21,true)]| 3=>[(26,true),(25,true),(24,true)]
  | 4=>[(29,true),(28,true),(27,true)]| 5=>[(32,true),(31,true),(30,true)]
  | 6=>[(35,true),(34,true),(33,true)]
  | 7=>[
   (0,false),(4,false),(18,false),(7,true),(24,false),(6,true),(17,false),
   (3,true)]
  | 8=>[
   (1,false),(5,false),(21,false),(9,true),(27,false),(8,true),(20,false),
   (4,true)]
  | 9=>[
   (2,false),(3,false),(15,false),(11,true),(30,false),(10,true),(23,false),
   (5,true)]
  | 10=>[
   (26,false),(7,false),(19,false),(8,false),(28,false),(13,false),(35,false),
   (12,true)]
  | 11=>[
   (29,false),(9,false),(22,false),(10,false),(31,false),(14,false),(34,false),
   (13,true)]
  | _=>[
   (32,false),(11,false),(16,false),(6,false),(25,false),(12,false),(33,false),
   (14,true)]
private def Vf (e : ℕ) (b : Bool) :ℕ:=
 match e,b with
 | 0,false=>0|0,true=>2|1,false=>0|1,true=>1|2,false=>0|2,true=>0
 | 3,false=>1|3,true=>7|4,false=>1|4,true=>7|5,false=>1|5,true=>7
 | 6,false=>3|6,true=>5|7,false=>1|7,true=>3|8,false=>3|8,true=>5
 | 9,false=>1|9,true=>3|10,false=>3|10,true=>5|11,false=>1|11,true=>3
 | 12,false=>5|12,true=>7|13,false=>5|13,true=>7|14,false=>5
 | 14,true=>7|15,false=>2|15,true=>2|16,false=>2|16,true=>1
 | 17,false=>6|17,true=>0|18,false=>2|18,true=>2|19,false=>2
 | 19,true=>1|20,false=>6|20,true=>0|21,false=>2|21,true=>2
 | 22,false=>2|22,true=>1|23,false=>6|23,true=>0|24,false=>4
 | 24,true=>2|25,false=>4|25,true=>1|26,false=>0|26,true=>0
 | 27,false=>4|27,true=>2|28,false=>4|28,true=>1|29,false=>0
 | 29,true=>0|30,false=>4|30,true=>2|31,false=>4|31,true=>1
 | 32,false=>0|32,true=>0|33,false=>6|33,true=>2|34,false=>6| 34,true=>1|_,false=>6|_,true=>0
private def ZO (v : ℕ) :Ls (Fn 36×Bool):=
 match v with
 | 0=>[(0,false),(3,false),(2,true)]| 1=>[(0,true),(1,false),(4,false)]
 | 2=>[(1,true),(2,false),(5,false)]| 3=>[(3,true),(17,true),(15,false)]
 | 4=>[(6,false),(16,true),(17,false)]| 5=>[(11,true),(15,true),(16,false)]
 | 6=>[(4,true),(20,true),(18,false)]| 7=>[(8,false),(19,true),(20,false)]
 | 8=>[(7,true),(18,true),(19,false)]| 9=>[(5,true),(23,true),(21,false)]
 | 10=>[(10,false),(22,true),(23,false)]| 11=>[(9,true),(21,true),(22,false)]
 | 12=>[(7,false),(26,true),(24,false)]| 13=>[(12,false),(25,true),(26,false)]
 | 14=>[(6,true),(24,true),(25,false)]| 15=>[(9,false),(29,true),(27,false)]
 | 16=>[(13,false),(28,true),(29,false)]| 17=>[(8,true),(27,true),(28,false)]
 | 18=>[(11,false),(32,true),(30,false)]| 19=>[(14,false),(31,true),(32,false)]
 | 20=>[(10,true),(30,true),(31,false)]| 21=>[(12,true),(35,true),(33,false)]
 | 22=>[(13,true),(34,true),(35,false)]| _=>[(14,true),(33,true),(34,false)]
private def Vr (e : ℕ) (b : Bool) :ℕ:=
 match e,b with
 | 0,false=>0|0,true=>0|1,false=>1|1,true=>0|2,false=>1|2,true=>2
 | 3,false=>1|3,true=>0|4,false=>2|4,true=>0|5,false=>2|5,true=>0
 | 6,false=>0|6,true=>0|7,false=>0|7,true=>0|8,false=>0|8,true=>0
 | 9,false=>0|9,true=>0|10,false=>0|10,true=>0|11,false=>0|11,true=>0
 | 12,false=>0|12,true=>0|13,false=>0|13,true=>0|14,false=>0
 | 14,true=>0|15,false=>2|15,true=>1|16,false=>2|16,true=>1
 | 17,false=>2|17,true=>1|18,false=>2|18,true=>1|19,false=>2
 | 19,true=>1|20,false=>2|20,true=>1|21,false=>2|21,true=>1
 | 22,false=>2|22,true=>1|23,false=>2|23,true=>1|24,false=>2
 | 24,true=>1|25,false=>2|25,true=>1|26,false=>2|26,true=>1
 | 27,false=>2|27,true=>1|28,false=>2|28,true=>1|29,false=>2
 | 29,true=>1|30,false=>2|30,true=>1|31,false=>2|31,true=>1
 | 32,false=>2|32,true=>1|33,false=>2|33,true=>1|34,false=>2| 34,true=>1|_,false=>2|_,true=>1
private lemma jV (o : Op (Fn 13)) : ((QX o).map qR).Nodup:=by
 apply List.Nodup.of_map (fun v:Fn 24=>v.1);rw[C4];rcases o with _|f
 · exact jp rfl
 · revert f;apply JZ<;>exact jp rfl
private lemma yH (v : Fn 24) : ((ZO v.1).map (fun d=>qR (dartRev 36 d))).Nodup:=by
 apply List.Nodup.of_map (fun x:Fn 24=>x.1);rw[C4]
 revert v;apply j2<;>exact jp rfl
private abbrev yB :zc where
 V:=24
 E:=36
 F:=13
 faces_pos:=by omega
 euler:=by omega
 src:=qR
 lf d:=Jl d.1.1 d.2
 qF0:=QX
 qP0 d:=Vf d.1.1 d.2
 hfpos:=by rintro⟨e,_|_⟩<;>(revert e;apply jZ<;>exact Nat.lt_of_sub_eq_succ rfl)
 hfget:=by rintro⟨e,_|_⟩<;>(revert e;apply jZ<;>(rfl))
 hftag:=by
  rintro(_|f)
  · intro i hi;rcases i with _|_|_|i<;>first|rfl|exact(Yh hi rfl).elim
  · revert f;apply JZ<;>intro i hi<;>(rcases i with _|_|_|_|_|_|_|_|_|i<;>
      first|rfl|exact(Qf hi rfl).elim|exact(Yo hi rfl).elim)
 qfc:=by
  rintro(_|f)
  · intro i hi;rcases i with _|_|_|i<;>first|rfl|exact(Yh hi rfl).elim
  · revert f;apply JZ<;>intro i hi<;>(rcases i with _|_|_|_|_|_|_|_|_|i<;>
      first|rfl|exact(Qf hi rfl).elim|exact(Yo hi rfl).elim)
 qfd o:=List.Nodup.of_map qR (jV o)
 qfn:=by
  rintro(_|f)
  · simp[QX]
  · revert f;apply JZ<;>exact Nat.lt_of_sub_eq_succ rfl
 qV0 v:=ZO v.1
 qQ0 d:=Vr d.1.1 d.2
 hvpos:=by rintro⟨e,_|_⟩<;>(revert e;apply jZ<;>exact Nat.lt_of_sub_eq_succ rfl)
 hvget:=by rintro⟨e,_|_⟩<;>(revert e;apply jZ<;>(rfl))
 hvtag:=by
  intro v;revert v;apply j2<;>intro i hi<;>(rcases i with _|_|_|i';rfl;rfl;rfl;
                                            exact Ez hi (Nat.not_lt.mpr (C0 3 i')))
 qvr:=by
  intro v;revert v;apply j2<;>intro i hi<;>(rcases i with _|_|_|i';rfl;rfl;rfl;
                                            exact Ez hi (Nat.not_lt.mpr (C0 3 i')))
 qvd v:=List.Nodup.of_map _ (yH v)
 qvn:=by apply j2<;>(change 0<3;omega)
 conn:=by
  let r:Fn 24->Fn 24->Prop:=fun a b=>∃ d:Fn 36×Bool,qR d=a∧qR (dartRev 36 d)=b
  have hs:∀(a b:Fn 24) (d:Fn 36×Bool),qR d=a->qR (dartRev 36 d)=b->Am r a 0->
   Am r b 0:=fun _ _ d ha hb h=>
   Relation.ReflTransGen.head ⟨dartRev 36 d,hb,by rw[zT];exact ha⟩ h
  have h0:Am r 0 0:=D5;have h1:=hs 0 1 (0,false) rfl rfl h0;have h2:=hs 0 2 (2,true) rfl rfl h0
  have h3:=hs 0 3 (3,false) rfl rfl h0;have h6:=hs 1 6 (4,false) rfl rfl h1
  have h9:=hs 2 9 (5,false) rfl rfl h2;have h5:=hs 3 5 (15,false) rfl rfl h3
  have h4:=hs 3 4 (17,true) rfl rfl h3;have h8:=hs 6 8 (18,false) rfl rfl h6
  have h7:=hs 6 7 (20,true) rfl rfl h6;have SK:=hs 9 11 (21,false) rfl rfl h9
  have WF:=hs 9 10 (23,true) rfl rfl h9;have dg:=hs 5 18 (11,true) rfl rfl h5
  have b0:=hs 4 14 (6,false) rfl rfl h4;have Xt:=hs 8 12 (7,true) rfl rfl h8
  have RF:=hs 7 17 (8,false) rfl rfl h7;have f4:=hs 11 15 (9,true) rfl rfl SK
  have Rz:=hs 10 20 (10,false) rfl rfl WF;have b1:=hs 18 19 (32,true) rfl rfl dg
  have b6:=hs 14 13 (25,false) rfl rfl b0;have b9:=hs 17 16 (28,false) rfl rfl RF
  have d4:=hs 19 23 (14,false) rfl rfl b1;have dC:=hs 13 21 (12,false) rfl rfl b6
  have fC:=hs 16 22 (13,false) rfl rfl b9
  have hall:∀ x:Fn 24,Am r x 0:=j2 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 WF SK Xt b6 b0 f4 b9 RF dg b1
    Rz dC fC d4
  exact fun u v=>D7 (hall u)
   (yr (fun _ _ ⟨d,ha,hb⟩=>⟨dartRev 36 d,hb,by rwa[zT]⟩) (hall v))
private abbrev cTD :Ah:=zc.qtd yB
private def qw (x : Fn 24) :Fn 24:=
 match x.1 with
 | 0=>1|1=>2|2=>0|3=>6|4=>7|5=>8|6=>9|7=>10|8=>11|9=>3
 | 10=>4|11=>5|12=>15|13=>16|14=>17|15=>18|16=>19|17=>20|18=>12| 19=>13|20=>14|21=>22|22=>23|_=>21
private lemma Xj :Ab qw:=by
 have h3:∀ x:Fn 24,qw (qw (qw x))=x:=by apply j2<;>(rfl)
 intro x y h;rw[←h3 x,←h3 y,h]
private lemma Xi {u v : Fn 24} (h : cTD.Adj u v) : cTD.Adj (qw u) (qw v):=by
 let de:ℕ->Fn 36×Bool:=fun e=>match e with
  | 0=>(1,false)|1=>(2,false)|2=>(0,false)|3=>(4,false)|4=>(5,false)
  | 5=>(3,false)|6=>(8,false)|7=>(9,false)|8=>(10,false)|9=>(11,false)
  | 10=>(6,false)|11=>(7,false)|12=>(13,false)|13=>(14,false)
  | 14=>(12,false)|15=>(18,false)|16=>(19,false)|17=>(20,false)
  | 18=>(21,false)|19=>(22,false)|20=>(23,false)|21=>(15,false)
  | 22=>(16,false)|23=>(17,false)|24=>(27,false)|25=>(28,false)
  | 26=>(29,false)|27=>(30,false)|28=>(31,false)|29=>(32,false)
  | 30=>(24,false)|31=>(25,false)|32=>(26,false)|33=>(35,false)| 34=>(33,false)|_=>(34,false)
 rcases h with⟨⟨⟨e,he⟩,_|_⟩,rfl,rfl⟩
 · have h1:∀ x:Fn 36,qR (de x.1)=qw (qR (x,false))∧qR (dartRev 36 (de x.1))=qw (qR (x,true)):=by
    apply jZ<;>exact⟨rfl,rfl⟩
   exact⟨de e,(h1 ⟨e,he⟩).1,(h1 ⟨e,he⟩).2⟩
 · have h1:∀ x:Fn 36,qR (dartRev 36 (de x.1))=qw (qR (x,true))∧
    qR (dartRev 36 (dartRev 36 (de x.1)))=qw (qR (x,false)):=by
    apply jZ<;>exact⟨rfl,rfl⟩
   exact⟨dartRev 36 (de e),(h1 ⟨e,he⟩).1,(h1 ⟨e,he⟩).2⟩
private lemma yb :∀{p:Ls (Fn 24)}, zx cTD p->zx cTD (p.map qw)
 | [],_=>trivial| [_],_=>trivial| _ ::y ::rest,⟨h1,h2⟩=>⟨Xi h1,yb (p:=y ::rest) h2⟩
private lemma yp :cTD.IsVertexThreeConnected:=by
 let R:Fn 24->Prop:=fun v=>v.1<3
 let I:Fn 24->Prop:=fun u=>∃(jT t₁ t₂:Ls (Fn 24)) (jy e₁ e₂:Fn 24),
   jT.getLast? =some jy∧t₁.getLast? =some e₁∧t₂.getLast? =some e₂∧
   R jy∧R e₁∧R e₂∧
   zx cTD (u ::jT)∧zx cTD (u ::t₁)∧
   zx cTD (u ::t₂)∧
   (∀ x,x∈jT->x∈t₁->False)∧(∀ x,x∈t₁->x∈t₂->False)∧
   (∀ x,x∈jT->x∈t₂->False)
 have J3:∀ u:Fn 24,I u->I (qw u):=by
  rintro u ⟨jT,t₁,t₂,jy,e₁,e₂,fE,KH,Ki,J5,ys,yt,dV,Jy,Ju,zN,zL,Kt⟩
  have hR:∀ e:Fn 24,R e->R (qw e):=by
   rintro⟨_|_|_|k,_⟩ h
   · exact Nat.succ_lt_succ (Nat.zero_lt_succ 1)
   · exact Nat.lt_succ_self 2
   · exact Nat.zero_lt_succ 2
   · exact Ez (show k+3<3 from h) (by omega)
  have hd:∀ a b:Ls (Fn 24),(∀ x,x∈a->x∈b->False)->∀ y,y∈a.map qw->y∈b.map qw->False:=by
   intro a b h _ ha hb
   rcases List.mem_map.mp ha with⟨JQ,QK,rfl⟩
   rcases List.mem_map.mp hb with⟨l,Qt,qr⟩
   exact h JQ QK (Xj qr▸Qt)
  exact⟨jT.map qw,t₁.map qw,t₂.map qw,qw jy,qw e₁,qw e₂,
   by simp[List.getLast?_map,fE],by simp[List.getLast?_map,KH],
   by simp[List.getLast?_map,Ki],hR jy J5,hR e₁ ys,hR e₂ yt,
   yb (p:=u ::jT) dV,yb (p:=u ::t₁) Jy,
   yb (p:=u ::t₂) Ju,hd jT t₁ zN,hd t₁ t₂ zL,hd jT t₂ Kt⟩
 have P:∀(Jk JQ l:Fn 24) (J5 ys yt:Ls (Fn 24)),cTD.Adj Jk JQ->cTD.Adj JQ l->cTD.Adj l Jk->
  J5.getLast? =some 0->ys.getLast? =some 1->yt.getLast? =some 2->
  zx cTD (Jk ::J5)->zx cTD (JQ ::ys)->
  zx cTD (l ::yt)->
  (∀ z,z∈Jk ::J5->z∈JQ ::ys->False)->
  (∀ z,z∈JQ ::ys->z∈l ::yt->False)->
  (∀ z,z∈Jk ::J5->z∈l ::yt->False)->
  I Jk∧I JQ∧I l:=by
  intro Jk JQ l J5 ys yt a01 a12 a20 l0 l1 l2 c0 c1 c2 d01 d12 d02
  have ZA:∀(a b c:Fn 24) (J G C:Ls (Fn 24)) (ea eb O:Fn 24),cTD.Adj a b->cTD.Adj a c->
   J.getLast? =some ea->G.getLast? =some eb->C.getLast? =some O->
   R ea->R eb->R O->
   zx cTD (a ::J)->zx cTD (b ::G)->
   zx cTD (c ::C)->
   (∀ z,z∈a ::J->z∈b ::G->False)->(∀ z,z∈b ::G->z∈c ::C->False)->
   (∀ z,z∈a ::J->z∈c ::C->False)->I a:=by
   intro a b c J G C ea eb O ab ac la lb lc X a1 Y ca cb cc Z S a0
   have hl:∀(y:Fn 24) (rs:Ls (Fn 24)) (e:Fn 24),rs.getLast? =some e->(y ::rs).getLast? =some e:=by
    intro _ rs _ h;cases rs with|nil=>cases h | cons _ _=>exact h
   exact⟨J,b ::G,c ::C,ea,eb,O,la,hl b G eb lb,hl c C O lc,X,a1,Y,
    ca,⟨ab,cb⟩,⟨ac,cc⟩,fun z hz=>Z z (List.mem_cons_of_mem a hz),S,
    fun z hz=>a0 z (List.mem_cons_of_mem a hz)⟩
  have Wd:R 0:=by change 0<3;omega
  have Xx:R 1:=by change 1<3;omega
  have X5:R 2:=by change 2<3;omega
  exact⟨ZA Jk JQ l J5 ys yt 0 1 2 a01 (z1 _ a20) l0 l1 l2 Wd Xx X5 c0 c1 c2 d01 d12 d02,
   ZA JQ l Jk ys yt J5 1 2 0 a12 (z1 _ a01) l1 l2 l0 Xx X5 Wd
    c1 c2 c0 d12 (fun z a b=>d02 z b a) (fun z a b=>d01 z b a),
   ZA l Jk JQ yt J5 ys 2 0 1 a20 (z1 _ a12) l2 l0 l1 X5 Wd Xx
    c2 c0 c1 (fun z a b=>d02 z b a) d01 (fun z a b=>d12 z b a)⟩
 obtain⟨RZ,RQ,H⟩:=P 3 4 5 [0] [14,12,8,6,1] [18,20,10,9,2]
  ⟨(17,true),rfl,rfl⟩ ⟨(16,true),rfl,rfl⟩ ⟨(15,true),rfl,rfl⟩ rfl rfl rfl
  ⟨⟨(3,true),rfl,rfl⟩,trivial⟩
  ⟨⟨(6,false),rfl,rfl⟩,⟨⟨(24,true),rfl,rfl⟩,⟨⟨(7,false),rfl,rfl⟩,⟨⟨(18,true),rfl,
  rfl⟩,⟨⟨(4,true),rfl,rfl⟩,trivial⟩⟩⟩⟩⟩
  ⟨⟨(11,true),rfl,rfl⟩,⟨⟨(30,false),rfl,rfl⟩,⟨⟨(10,true),rfl,rfl⟩,⟨⟨(23,false),
  rfl,rfl⟩,⟨⟨(5,true),rfl,rfl⟩,trivial⟩⟩⟩⟩⟩
  (z4 rfl) (z4 rfl) (z4 rfl)
 obtain⟨r,q,B⟩:=P 14 12 13 [4,3,0] [8,6,1] [21,22,16,15,11,9,2]
  ⟨(24,true),rfl,rfl⟩ ⟨(26,true),rfl,rfl⟩ ⟨(25,true),rfl,rfl⟩ rfl rfl rfl
  ⟨⟨(6,true),rfl,rfl⟩,⟨⟨(17,false),rfl,rfl⟩,⟨⟨(3,true),rfl,rfl⟩,trivial⟩⟩⟩
  ⟨⟨(7,false),rfl,rfl⟩,⟨⟨(18,true),rfl,rfl⟩,⟨⟨(4,true),rfl,rfl⟩,trivial⟩⟩⟩
  ⟨⟨(12,false),rfl,rfl⟩,⟨⟨(35,true),rfl,rfl⟩,⟨⟨(13,true),rfl,rfl⟩,⟨⟨(29,false),
  rfl,rfl⟩,⟨⟨(9,false),rfl,rfl⟩,⟨⟨(21,true),rfl,rfl⟩,⟨⟨(5,true),rfl,rfl⟩,
  trivial⟩⟩⟩⟩⟩⟩⟩
  (z4 rfl) (z4 rfl) (z4 rfl)
 obtain⟨o,a3,a2⟩:=P 21 22 23 [13,14,4,3,0] [16,17,7,6,1] [19,20,10,9,2]
  ⟨(35,true),rfl,rfl⟩ ⟨(34,true),rfl,rfl⟩ ⟨(33,true),rfl,rfl⟩ rfl rfl rfl
  ⟨⟨(12,true),rfl,rfl⟩,⟨⟨(25,true),rfl,rfl⟩,⟨⟨(6,true),rfl,rfl⟩,⟨⟨(17,false),rfl,
  rfl⟩,⟨⟨(3,true),rfl,rfl⟩,trivial⟩⟩⟩⟩⟩
  ⟨⟨(13,true),rfl,rfl⟩,⟨⟨(28,true),rfl,rfl⟩,⟨⟨(8,true),rfl,rfl⟩,⟨⟨(20,false),rfl,
  rfl⟩,⟨⟨(4,true),rfl,rfl⟩,trivial⟩⟩⟩⟩⟩
  ⟨⟨(14,true),rfl,rfl⟩,⟨⟨(31,true),rfl,rfl⟩,⟨⟨(10,true),rfl,rfl⟩,⟨⟨(23,false),rfl,
  rfl⟩,⟨⟨(5,true),rfl,rfl⟩,trivial⟩⟩⟩⟩⟩
  (z4 rfl) (z4 rfl) (z4 rfl)
 refine q6 cTD (by change 4≤24;omega) R ?_ ?_ ?_
 · intro a b
   obtain h0|h1|h2:=zz a b [0] [1] [2] (z4 rfl) (z4 rfl) (z4 rfl)
   · exact⟨0,by change 0<3;omega,(h0 0 (by simp)).1,(h0 0 (by simp)).2⟩
   · exact⟨1,by change 1<3;omega,(h1 1 (by simp)).1,(h1 1 (by simp)).2⟩
   · exact⟨2,by change 2<3;omega,(h2 2 (by simp)).1,(h2 2 (by simp)).2⟩
 · rintro a b ⟨ys,Wt⟩ ⟨yt,GC⟩ YO XB Q T gH U;change ys<3 at YO;change yt<3 at XB
   by_cases qr:(⟨ys,Wt⟩:Fn 24)=⟨yt,GC⟩
   · rw[qr];exact D5
   · refine z7 Q T gH U ?_
     rcases ys with _|_|_|ys<;>rcases yt with _|_|_|yt<;>first
      | omega|exact Ez rfl qr
      | exact⟨(0,false),rfl,rfl⟩|exact⟨(0,true),rfl,rfl⟩
      | exact⟨(1,false),rfl,rfl⟩|exact⟨(1,true),rfl,rfl⟩
      | exact⟨(2,false),rfl,rfl⟩|exact⟨(2,true),rfl,rfl⟩
 · apply j2
   · intro h;exact Ez (Nat.zero_lt_succ 2) h
   · intro h;exact Ez (Nat.succ_lt_succ (Nat.zero_lt_succ 1)) h
   · intro h;exact Ez (Nat.lt_succ_self 2) h
   · intro _;exact RZ
   · intro _;exact RQ
   · intro _;exact H
   · intro _;exact J3 3 RZ
   · intro _;exact J3 4 RQ
   · intro _;exact J3 5 H
   · intro _;exact J3 6 (J3 3 RZ)
   · intro _;exact J3 7 (J3 4 RQ)
   · intro _;exact J3 8 (J3 5 H)
   · intro _;exact q
   · intro _;exact B
   · intro _;exact r
   · intro _;exact J3 12 q
   · intro _;exact J3 13 B
   · intro _;exact J3 14 r
   · intro _;exact J3 15 (J3 12 q)
   · intro _;exact J3 16 (J3 13 B)
   · intro _;exact J3 17 (J3 14 r)
   · intro _;exact o
   · intro _;exact J3 21 o
   · intro _;exact J3 22 (J3 21 o)
private lemma pCbC : cTD.numVertices=24∧cTD.numEdges=36∧ cTD.numFaces=13∧cTD.IsWeinbaumDiskShape∧
  cTD.IsSimple3ConnectedPolyhedral∧cTD.IsCubic∧
  cTD.HasFarkasPerimeterObstruction∧
  ¬cTD.IsEqualPerimeterAdmissible∧
  ¬cTD.IsOneRelatorRealizable:=by
 have l:cTD.IsCubic:=by apply j2<;>exact(zc.qvd1 yB _).trans rfl
 have Yg:cTD.IsWeinbaumDiskShape:=
  ⟨fun v hv=>by rw[l v] at hv;omega,fun v hv=>by rw[l v] at hv;omega,fun f d₁ d₂ h₁ h₂ hs=>
    zc.qfi1 yB (some f) (jV (some f)) h₁ h₂ hs⟩
 have YQ:cTD.IsSimple3ConnectedPolyhedral:={
   loop_free:=by
    have B:∀ e:Fn 36,qR (e,false)≠qR (e,true):=by apply jZ<;>(intro h;cases cA Fin.val h)
    rintro⟨e,_|_⟩
    · exact B e
    · exact(B e).symm
   no_parallel_edges:=fun _ _ hs hd=>zc.qnp1 yB (fun v=>by exact yH v) hs hd
   min_degree_three:=fun v=>by rw[l v]
   simple_outer:=fun d₁ d₂ h₁ h₂ hs=>zc.qfi1 yB none (jV none) h₁ h₂ hs
   three_connected:=yp}
 have C:cTD.HasFarkasPerimeterObstruction:=by
  let yi:Fn 13->ℤ:=fun f=>if f.1<7 then -6 else 7;let y:Fn 13->ℚ:=fun f=>(yi f:ℚ)
  have QO:∑ f:Fn 13,y f=0:=by
   have o:∑ f:Fn 13,yi f=0:=by
    change ∑ f:Fn 13,(fun i=>if i<7 then(-6:ℤ) else 7) f.1=0
    rw[Fin.sum_univ_eq_sum_range (fun i=>if i<7 then(-6:ℤ) else 7) 13];rfl
   have ZN:=cA (Int.cast (R:=ℚ)) o;have hm:=map_sum (Int.castRingHom ℚ) yi Finset.univ
   simp only[eq_intCast] at hm;exact hm.symm.trans (by simpa only[Int.cast_zero] using ZN)
  have XH:∀ e:Fn 36,(1:ℚ)≤cTD.edgeFaceLoad y e:=by
   have q:∀ e:Fn 36,(1:ℤ)≤(match Jl e.1 false with|some f=>yi f|none=>0)+
    (match Jl e.1 true with|some f=>yi f|none=>0):=by
    apply jZ<;>exact Int.ofNat_le.mpr (Dv (Nat.zero_lt_succ _))
   intro e
   have hc:((1:ℤ):ℚ)≤(((match Jl e.1 false with|some f=>yi f|none=>0)+
     (match Jl e.1 true with|some f=>yi f|none=>0):ℤ):ℚ):=
    Int.cast_le.mpr (q e)
   rw[Int.cast_one,Int.cast_add] at hc;refine le_trans hc (le_of_eq ?_)
   dsimp only[PlanarDiskComplex.edgeFaceLoad,cTD,zc.qtd,yB,y]
   cases Jl e.1 false<;>cases Jl e.1 true<;>simp
  exact⟨y,QO,fun e=>le_trans zero_le_one (XH e),⟨0,lt_of_lt_of_le zero_lt_one (XH 0)⟩⟩
 have r:¬cTD.IsEqualPerimeterAdmissible:=fun qr=>(equalPerimeter_iff_no_farkas_proof cTD).mp qr C
 exact⟨rfl,rfl,rfl,Yg,YQ,l,C,r,fun⟨R⟩=>r ⟨realizable_to_equalPerimeter R⟩⟩
private def zC (M k : ℕ) (hk : k ≤ 3 * M) :Fn (8*M+4):=⟨k,by omega⟩
private def zR (M j : ℕ) (hj : j ≤ M) :Fn (8*M+4):=⟨3*M+1+j,by omega⟩
private def jG (M : ℕ) :Fn (8*M+4):=⟨4*M+2,by omega⟩
private def jP (M : ℕ) :Fn (8*M+4):=⟨4*M+3,by omega⟩
private def zA (M j a : ℕ) (hj : j < M) (ha : a < 3) :Fn (8*M+4):= ⟨4*M+4+4*j+a,by omega⟩
private def jh (M j : ℕ) (hj : j < M) :Fn (8*M+4):= ⟨4*M+4+4*j+3,by omega⟩
private def zh (M j r : ℕ) (hj : j < M) (hr : r < 17) :Fn (17*M+6):= ⟨17*j+r,by omega⟩
private def zr (M s : ℕ) (hs : s < 6) :Fn (17*M+6):=⟨17*M+s,by omega⟩
private def qs (M j q : ℕ) (hj : j < M) (hq : q < 9) :Fn (9*M+3):= ⟨9*j+q,by omega⟩
private def z3 (M s : ℕ) (hs : s < 3) :Fn (9*M+3):=⟨9*M+s,by omega⟩
private lemma zm (M j r : ℕ) (hj : j < M) (hr : r < 17) :
 (zh M j r hj hr).1<17*M:=by dsimp[zh];omega
private lemma zn (M j r : ℕ) (hj : j < M) (hr : r < 17) :
 (zh M j r hj hr).1/17=j:=by dsimp[zh];omega
private lemma zl (M j r : ℕ) (hj : j < M) (hr : r < 17) :
 (zh M j r hj hr).1%17=r:=by dsimp[zh];omega
private lemma q5 (M j q : ℕ) (hj : j < M) (hq : q < 9) : (qs M j q hj hq).1<9*M:=by dsimp[qs];omega
private lemma qS (M j q : ℕ) (hj : j < M) (hq : q < 9) : (qs M j q hj hq).1/9=j:=by dsimp[qs];omega
private lemma qH (M j q : ℕ) (hj : j < M) (hq : q < 9) : (qs M j q hj hq).1%9=q:=by dsimp[qs];omega
private def qM (M j : ℕ) (_hj : j < M) :Fn (17*M+6)×Bool:=
 if h:j+1<M then(zh M (j+1) 4 h (by omega),true)
 else(zr M 0 (by omega),false)
private def zu (M : ℕ) (e : Fn (17 * M + 6)) :Fn (8*M+4)×Fn (8*M+4):=
 if h:e.1<17*M then let j:=e.1/17
  have hj:j<M:=by omega
  let u0:=zR M j (by omega);let u1:=zR M (j+1) (by omega);let u2:=zC M (3*j+3) (by omega)
  let u3:=zC M (3*j+2) (by omega);let u4:=zC M (3*j+1) (by omega);let u5:=zC M (3*j) (by omega)
  let o0:=zA M j 0 hj (by omega);let o1:=zA M j 1 hj (by omega);let o2:=zA M j 2 hj (by omega)
  let z:=jh M j hj
  match e.1%17 with
  | 0=>(u0,u1)|1=>(u2,u3)|2=>(u3,u4)|3=>(u4,u5)|4=>(u5,u0)
  | 5=>(o0,u0)|6=>(u1,o0)|7=>(o1,u2)|8=>(u3,o1)|9=>(o2,u4)
  | 10=>(u5,o2)|11=>(o0,o1)|12=>(o1,o2)|13=>(o2,o0)| 14=>(z,o0)|15=>(z,o1)|_=>(z,o2)
 else match e.1-17*M with
  | 0=>(zR M M (Ej M),zC M (3*M) (Ej _))| 1=>(jG M,zC M 0 (A2 _))| 2=>(zC M (3*M) (Ej _),jG M)
  | 3=>(zR M 0 (A2 _),jP M)| 4=>(jP M,zR M M (Ej M))| _=>(jG M,jP M)
private def zi (M : ℕ) (d : Fn (17 * M + 6) × Bool) :Fn (8*M+4):=
 if d.2 then(zu M d.1).2 else(zu M d.1).1
private def zP (M : ℕ) (d : Fn (17 * M + 6) × Bool) :Op (Fn (9*M+3)):=
 if h:d.1.1<17*M then let j:=d.1.1/17
  have hj:j<M:=by omega
  match d.1.1%17,d.2 with
  | 0,false=>some (qs M j 0 hj (by omega))| 0,true=>some (z3 M 1 (by omega))
  | 1,false=>some (qs M j 1 hj (by omega))| 1,true=>some (z3 M 0 (by omega))
  | 2,false=>some (qs M j 4 hj (by omega))| 2,true=>some (z3 M 0 (by omega))
  | 3,false=>some (qs M j 2 hj (by omega))| 3,true=>some (z3 M 0 (by omega))
  | 4,false=>some (qs M j 5 hj (by omega))
  | 4,true=>
    if Qs:j=0 then some (z3 M 2 (by omega))
    else some (qs M (j-1) 3 (by omega) (by omega))
  | 5,false=>some (qs M j 0 hj (by omega))| 5,true=>some (qs M j 5 hj (by omega))
  | 6,false=>some (qs M j 0 hj (by omega))| 6,true=>some (qs M j 3 hj (by omega))
  | 7,false=>some (qs M j 1 hj (by omega))| 7,true=>some (qs M j 3 hj (by omega))
  | 8,false=>some (qs M j 1 hj (by omega))| 8,true=>some (qs M j 4 hj (by omega))
  | 9,false=>some (qs M j 2 hj (by omega))| 9,true=>some (qs M j 4 hj (by omega))
  | 10,false=>some (qs M j 2 hj (by omega))| 10,true=>some (qs M j 5 hj (by omega))
  | 11,false=>some (qs M j 6 hj (by omega))| 11,true=>some (qs M j 3 hj (by omega))
  | 12,false=>some (qs M j 7 hj (by omega))| 12,true=>some (qs M j 4 hj (by omega))
  | 13,false=>some (qs M j 8 hj (by omega))| 13,true=>some (qs M j 5 hj (by omega))
  | 14,false=>some (qs M j 6 hj (by omega))| 14,true=>some (qs M j 8 hj (by omega))
  | 15,false=>some (qs M j 7 hj (by omega))| 15,true=>some (qs M j 6 hj (by omega))
  | _,false=>some (qs M j 8 hj (by omega))| _,true=>some (qs M j 7 hj (by omega))
 else match d.1.1-17*M,d.2 with
  | 0,false=>
   if hM:0<M then some (qs M (M-1) 3 (by omega) (by omega)) else none
  | 0,true=>none| 1,false=>some (z3 M 0 (by omega))| 1,true=>some (z3 M 2 (by omega))
  | 2,false=>some (z3 M 0 (by omega))| 2,true=>none| 3,false=>some (z3 M 1 (by omega))
  | 3,true=>some (z3 M 2 (by omega))| 4,false=>some (z3 M 1 (by omega))| 4,true=>none
  | _,false=>some (z3 M 2 (by omega))| _,true=>none
private def zG (M k : ℕ) (hk : k < 3 * M) :Fn (17*M+6)×Bool:=
 let j:=k/3;have hj:j<M:=by omega
 match k%3 with
 | 0=>(zh M j 3 hj (by omega),true)| 1=>(zh M j 2 hj (by omega),true)
 | _=>(zh M j 1 hj (by omega),true)
private def zg (M : ℕ) (hM : 1 ≤ M) (o : Op (Fn (9 * M + 3))) : Ls (Fn (17*M+6)×Bool):=
 match o with
 | none=>
  [(zr M 2 (by omega),true),(zr M 0 (by omega),true),
     (zr M 4 (by omega),true),(zr M 5 (by omega),true)]
 | some f=>
  if hf:f.1<9*M then let j:=f.1/9
   have hj:j<M:=by omega
   let c:=fun(r:ℕ) (hr:r<17)=>zh M j r hj hr
   match f.1%9 with
   | 0=>[(c 0 (by omega),false),(c 6 (by omega),false),(c 5 (by omega),false)]
   | 1=>[(c 1 (by omega),false),(c 8 (by omega),false),(c 7 (by omega),false)]
   | 2=>[(c 3 (by omega),false),(c 10 (by omega),false),(c 9 (by omega),false)]
   | 3=>[qM M j hj,(c 7 (by omega),true),(c 11 (by omega),true),
      (c 6 (by omega),true)]
   | 4=>[(c 2 (by omega),false),(c 9 (by omega),true),(c 12 (by omega),true),
      (c 8 (by omega),true)]
   | 5=>[(c 4 (by omega),false),(c 5 (by omega),true),(c 13 (by omega),true),
      (c 10 (by omega),true)]
   | 6=>[(c 14 (by omega),false),(c 11 (by omega),false),(c 15 (by omega),true)]
   | 7=>[(c 15 (by omega),false),(c 12 (by omega),false),(c 16 (by omega),true)]
   | _=>[(c 16 (by omega),false),(c 13 (by omega),false),(c 14 (by omega),true)]
  else match f.1-9*M with
   | 0=>
    List.ofFn (fun i:Fn (3*M+2)=>if i.1=0 then(zr M 2 (by omega),false)
     else if i.1=1 then(zr M 1 (by omega),false)
     else zG M (i.1-2) (by omega))
   | 1=>
    List.ofFn (fun i:Fn (M+2)=>if i.1=0 then(zr M 3 (by omega),false)
     else if i.1=1 then(zr M 4 (by omega),false)
     else(zh M (M-1-(i.1-2)) 0 (by omega) (by omega),true))
   | _=>
    [(zr M 1 (by omega),true),(zr M 5 (by omega),false),
       (zr M 3 (by omega),true),(zh M 0 4 (by omega) (by omega),true)]
private def zE (M : ℕ) (d : Fn (17 * M + 6) × Bool) :ℕ:=
 if d.1.1<17*M then let j:=d.1.1/17
  match d.1.1%17,d.2 with
  | 0,false=>0|0,true=>2+(M-1-j)| 1,false=>0|1,true=>2+(3*j+2)| 2,false=>0|2,true=>2+(3*j+1)
  | 3,false=>0|3,true=>2+3*j| 4,false=>0|4,true=>if j=0 then 3 else 0| 5,false=>2|5,true=>1
  | 6,false=>1|6,true=>3| 7,false=>2|7,true=>1| 8,false=>1|8,true=>3| 9,false=>2|9,true=>1
  | 10,false=>1|10,true=>3| 11,false=>1|11,true=>2| 12,false=>1|12,true=>2| 13,false=>1|13,true=>2
  | 14,false=>0|14,true=>2| 15,false=>0|15,true=>2| _,false=>0|_,true=>2
 else match d.1.1-17*M,d.2 with
  | 0,false=>0|0,true=>1| 1,false=>1|1,true=>0| 2,false=>0|2,true=>0| 3,false=>0|3,true=>2
  | 4,false=>1|4,true=>2| _,false=>1|_,true=>3
private def zp (M : ℕ) (hM : 1 ≤ M) (v : Fn (8 * M + 4)) : Ls (Fn (17*M+6)×Bool):=
 if hT:v.1≤3*M then if Ve:v.1=0 then [(zh M 0 3 hM (by omega),true),(zr M 1 (by omega),true),
      (zh M 0 4 hM (by omega),false),(zh M 0 10 hM (by omega),false)]
  else if U5:v.1=3*M then [(zh M (M-1) 1 (by omega) (by omega),false),
      (zh M (M-1) 7 (by omega) (by omega),true),
      (zr M 0 (by omega),true),(zr M 2 (by omega),false)]
  else let j:=v.1/3
   have hj:j<M:=by omega
   match v.1%3 with
   | 0=>
    have Qc:j-1<M:=(by dsimp only[j];omega)
    [(zh M (j-1) 1 Qc (by omega),false),(zh M (j-1) 7 Qc (by omega),true),
       (zh M j 4 hj (by omega),false),(zh M j 10 hj (by omega),false),
       (zh M j 3 hj (by omega),true)]
   | 1=>
    [(zh M j 2 hj (by omega),true),(zh M j 3 hj (by omega),false),(zh M j 9 hj (by omega),true)]
   | _=>
    [(zh M j 1 hj (by omega),true),(zh M j 2 hj (by omega),false),(zh M j 8 hj (by omega),false)]
 else if hB:v.1≤4*M+1 then let j:=v.1-(3*M+1)
  if Qs:j=0 then [(zh M 0 0 hM (by omega),false),(zh M 0 5 hM (by omega),true),
      (zh M 0 4 hM (by omega),true),(zr M 3 (by omega),false)]
  else if Ko:j=M then [(zh M (M-1) 0 (by omega) (by omega),true),(zr M 4 (by omega),true),
      (zr M 0 (by omega),false),(zh M (M-1) 6 (by omega) (by omega),false)]
  else have hj:j<M:=by omega
   have Qc:j-1<M:=(by dsimp only[j];omega)
   [(zh M (j-1) 0 Qc (by omega),true),(zh M j 0 hj (by omega),false),
      (zh M j 5 hj (by omega),true),(zh M j 4 hj (by omega),true),
      (zh M (j-1) 6 Qc (by omega),false)]
 else if v.1=4*M+2 then
  [(zr M 1 (by omega),false),(zr M 2 (by omega),true),(zr M 5 (by omega),false)]
 else if hQ:v.1=4*M+3 then
  [(zr M 3 (by omega),true),(zr M 5 (by omega),true),(zr M 4 (by omega),false)]
 else let k:=v.1-(4*M+4)
  let j:=k/4;have hj:j<M:=by omega
  let c:=fun(r:ℕ) (hr:r<17)=>zh M j r hj hr
  match k%4 with
  | 0=>[(c 5 (by omega),false),(c 6 (by omega),true),(c 11 (by omega),false),
     (c 14 (by omega),true),(c 13 (by omega),true)]
  | 1=>[(c 7 (by omega),false),(c 8 (by omega),true),(c 12 (by omega),false),
     (c 15 (by omega),true),(c 11 (by omega),true)]
  | 2=>[(c 9 (by omega),false),(c 10 (by omega),true),(c 13 (by omega),false),
     (c 16 (by omega),true),(c 12 (by omega),true)]
  | _=>[(c 14 (by omega),false),(c 15 (by omega),false),(c 16 (by omega),false)]
private def jY (M : ℕ) (d : Fn (17 * M + 6) × Bool) :ℕ:=
 if d.1.1<17*M then let j:=d.1.1/17
  match d.1.1%17,d.2 with
  | 0,false=>if j=0 then 0 else 1| 0,true=>0| 1,false=>0|1,true=>0| 2,false=>1|2,true=>0
  | 3,false=>1|3,true=>if j=0 then 0 else 4| 4,false=>2|4,true=>if j=0 then 2 else 3
  | 5,false=>0|5,true=>if j=0 then 1 else 2| 6,false=>if j+1=M then 3 else 4|6,true=>1
  | 7,false=>0|7,true=>1| 8,false=>2|8,true=>1| 9,false=>0|9,true=>2| 10,false=>3|10,true=>1
  | 11,false=>2|11,true=>4| 12,false=>2|12,true=>4| 13,false=>2|13,true=>4| 14,false=>0|14,true=>3
  | 15,false=>1|15,true=>3| _,false=>2|_,true=>3
 else match d.1.1-17*M,d.2 with
  | 0,false=>2|0,true=>2| 1,false=>0|1,true=>1| 2,false=>3|2,true=>1| 3,false=>3|3,true=>0
  | 4,false=>2|4,true=>1| _,false=>2|_,true=>1
private lemma qG (M k : ℕ) (hk : k < 3 * M) : zi M (zG M k hk)=zC M k (by omega)∧
   zi M (dartRev (17*M+6) (zG M k hk))=zC M (k+1) (by omega)∧
   zP M (zG M k hk)=some (z3 M 0 (by omega))∧
   zE M (zG M k hk)=2+k:=by
 have S5:k%3=0∨k%3=1∨k%3=2:=by omega
 have ZW:∀ r<17,(17*(k/3)+r)/17=k/3∧(17*(k/3)+r)%17=r∧
  17*(k/3)+r<17*M:=fun r hr=>⟨by omega,by omega,by omega⟩
 rcases S5 with hr|hr|hr
 · obtain⟨hd,hm,jW⟩:=ZW 3 (by omega)
   simp only[zG,hr,zi,dartRev,Equiv.coe_fn_mk,zu,zh,jW,↓reduceDIte,
    hd,hm,Bool.not_true,Bool.false_eq_true,↓reduceIte,zP,zE,zC,Aw]
   exact⟨by omega,by omega,trivial,by omega⟩
 · obtain⟨hd,hm,jW⟩:=ZW 2 (by omega)
   simp only[zG,hr,zi,dartRev,Equiv.coe_fn_mk,zu,zh,jW,↓reduceDIte,
    hd,hm,Bool.not_true,Bool.false_eq_true,↓reduceIte,zP,zE,zC,Aw]
   exact⟨by omega,by omega,trivial,by omega⟩
 · obtain⟨hd,hm,jW⟩:=ZW 1 (by omega)
   simp only[zG,hr,zi,dartRev,Equiv.coe_fn_mk,zu,zh,jW,↓reduceDIte,
    hd,hm,Bool.not_true,Bool.false_eq_true,↓reduceIte,zP,zE,zC,Aw]
   exact⟨by omega,by omega,trivial,by omega⟩
private lemma yv (M : ℕ) (hM : 1 ≤ M) (o : Op (Fn (9 * M + 3))) : ((zg M hM o).map (zi M)).Nodup:=by
 have B:∀{m:ℕ} (g:Fn m->Fn (17*M+6)×Bool),(∀ a b:Fn m,(zi M (g a)).1=(zi M (g b)).1->a=b)->
  ((List.ofFn g).map (zi M)).Nodup:=by
  intro m g Ra;rw[E6]
  intro⟨a,ha⟩ ⟨b,hb⟩ qr
  simp only[B5,B4] at ha hb
  have hv:(zi M (g ⟨a,ha⟩)).1=(zi M (g ⟨b,hb⟩)).1:=by simpa using cA Fin.val qr
  have W5:=Ra ⟨a,ha⟩ ⟨b,hb⟩ hv;exact fx (Fin.mk.inj W5)
 have h3:∀ a b c:Fn (17*M+6)×Bool,(zi M a).1≠(zi M b).1->(zi M a).1≠(zi M c).1->
  (zi M b).1≠(zi M c).1->([a,b,c].map (zi M)).Nodup:=by
  intro a b c h1 h2 h3;simp[Fin.ext_iff,h1,h2,h3]
 have h4:∀ a b c d:Fn (17*M+6)×Bool,(zi M a).1≠(zi M b).1->(zi M a).1≠(zi M c).1->
  (zi M a).1≠(zi M d).1->(zi M b).1≠(zi M c).1->
  (zi M b).1≠(zi M d).1->(zi M c).1≠(zi M d).1->
  ([a,b,c,d].map (zi M)).Nodup:=by
  intro a b c d h1 h2 h3 l h5 h6;simp[Fin.ext_iff,h1,h2,h3,l,h5,h6]
 have Jz:∀ j r (hj:j<M) (hr:r<17),(17*j+r<17*M)∧(17*j+r)/17=j∧(17*j+r)%17=r:=
  fun j r hj hr=>⟨by omega,by omega,by omega⟩
 have C:∀ j (hj:j<M),(zi M (qM M j hj)).1=3*M+1+(j+1):=by
  intro j hj;dsimp only[qM]
  split_ifs with h1
  · simp[zi,zu,zh,show 17*(j+1)+4<17*M by omega,show(17*(j+1)+4)/17=j+1 by omega,
     show(17*(j+1)+4)%17=4 by omega,zR]
  · have:j+1=M:=by omega
    simp[zi,zu,zr,zR,this]
 rcases o with _|f
 · dsimp only[zg]
   apply h4<;>simp[zi,zu,zr,jG,jP,zC,zR]<;>omega
 · dsimp only[zg]
   split_ifs with hf
   · let j:=f.1/9;have hj:f.1/9<M:=by omega
     set q:=f.1%9;have hq:q<9:=An _ (by omega);rcases q with _|_|_|_|_|_|_|_|_|q
     · apply h3<;>simp[zi,zu,zm,zn,zl,zR,zA]<;>omega
     · apply h3<;>simp[zi,zu,zm,zn,zl,zC,zA]<;>omega
     · apply h3<;>simp[zi,zu,zm,zn,zl,zC,zA]<;>omega
     · simp only[List.map_cons,List.map_nil]
       apply h4<;>(first|rw[C] | skip)<;>
        simp only[zi,zu,zm,zn,zl,↓reduceDIte,↓reduceIte,zC,zR,zA]<;>omega
     · apply h4<;>simp[zi,zu,zm,zn,zl,zC,zA]<;>omega
     · apply h4<;>simp[zi,zu,zm,zn,zl,zC,zR,zA]<;>omega
     · apply h3<;>simp[zi,zu,zm,zn,zl,jh,zA]
     · apply h3<;>simp[zi,zu,zm,zn,zl,jh,zA]
     · apply h3<;>simp[zi,zu,zm,zn,zl,jh,zA]
     · omega
   · set s:=f.1-9*M;have hs:s<3:=by omega
     rcases s with _|_|_|s
     · refine B _ (fun a b qr=>fx ?_)
       have Zm:∀ x:Fn (3*M+2),(zi M (if x.1=0 then(zr M 2 (by omega),false)
          else if x.1=1 then(zr M 1 (by omega),false)
          else zG M (x.1-2) (by omega))).1=
          if x.1=0 then 3*M else if x.1=1 then 4*M+2 else x.1-2:=by
        intro x;split_ifs with h0 h1
        · simp[zi,zu,zr,zC]
        · simp[zi,zu,zr,jG]
        · rw[(qG M (x.1-2) (by omega)).1];rfl
       rw[Zm a,Zm b] at qr
       have:=a.2;have:=b.2;split_ifs at qr<;>omega
     · refine B _ (fun a b qr=>fx ?_)
       have Zm:∀ x:Fn (M+2),(zi M (if x.1=0 then(zr M 3 (by omega),false)
          else if x.1=1 then(zr M 4 (by omega),false)
          else(zh M (M-1-(x.1-2)) 0 (by omega) (by omega),true))).1=
          if x.1=0 then 3*M+1 else if x.1=1 then 4*M+3
          else 3*M+1+(M-(x.1-2)):=by
        intro x;split_ifs with h0 h1
        · simp[zi,zu,zr,zR]
        · simp[zi,zu,zr,jP]
        · set jx:=M-1-(x.1-2);have G:jx<M:=by have:=x.2;omega
          simp[zi,zu,zm,zn,zl,zR];omega
       rw[Zm a,Zm b] at qr
       have:=a.2;have:=b.2;split_ifs at qr<;>omega
     · apply h4<;>simp[zi,zu,zr,zm,zn,zl,zC,jG,jP,zR]<;>omega
     · omega
private lemma Yp (M : ℕ) (hM : 1 ≤ M) (v : Fn (8 * M + 4)) :
 ((zp M hM v).map (fun d=>zi M (dartRev (17*M+6) d))).Nodup:=by
 have Jz:∀ j r (hj:j<M) (hr:r<17),(17*j+r<17*M)∧(17*j+r)/17=j∧(17*j+r)%17=r:=
  fun j r hj hr=>⟨by omega,by omega,by omega⟩
 apply List.Nodup.of_map (fun x:Fn (8*M+4)=>x.1)
 rw[C4];dsimp only[zp]
 split_ifs with hT Ve U5 hB Qs Ko hP hQ
 · simp[dartRev,zi,zu,zr,zm,zn,zl,zC,jG,zR,zA];omega
 · have yO:M-1<M:=by omega
   simp[dartRev,zi,zu,zr,zm,zn,zl,zC,jG,zR,zA];omega
 · let j:=v.1/3;have hj:v.1/3<M:=by omega
   set r:=v.1%3;have hr:r<3:=by omega
   rcases r with _|_|_|r
   · have Qc:j-1<M:=(by dsimp only[j];omega)
     simp[dartRev,zi,zu,zm,zn,zl,zC,zR,zA];omega
   · simp[dartRev,zi,zu,zm,zn,zl,zC,zA];omega
   · simp[dartRev,zi,zu,zm,zn,zl,zC,zA];omega
   · omega
 · simp[dartRev,zi,zu,zr,zm,zn,zl,zR,zA,zC,jP];omega
 · have yO:M-1<M:=by omega
   simp[dartRev,zi,zu,zr,zm,zn,zl,zR,zA,zC,jP];omega
 · let j:=v.1-(3*M+1);have hj:v.1-(3*M+1)<M:=by omega
   simp[dartRev,zi,zu,zm,zn,zl,zR,zA,zC];omega
 · simp[dartRev,zi,zu,zr,zC,jP];omega
 · simp[dartRev,zi,zu,zr,zR,jG];omega
 · set k:=v.1-(4*M+4);set j:=k/4;have hj:j<M:=by have:=v.2;omega
   set a:=k%4;have ha:a<4:=by omega
   rcases a with _|_|_|_|a
   · simp[dartRev,zi,zu,zm,zn,zl,zR,zA,jh];omega
   · simp[dartRev,zi,zu,zm,zn,zl,zC,zA,jh];omega
   · simp[dartRev,zi,zu,zm,zn,zl,zC,zA,jh];omega
   · simp[dartRev,zi,zu,zm,zn,zl,zA]
   · omega
private lemma Wh (M : ℕ) (hM : 1 ≤ M) : ∀ d:Fn (17*M+6)×Bool, ∃ h:jY M d< (zp M hM (zi M d)).length,
   (zp M hM (zi M d))[jY M d]'h=d:=by
 rintro⟨⟨e,he⟩,b⟩
 have ZA:∀(hp:jY M (⟨e,he⟩,b)<(zp M hM (zi M (⟨e,he⟩,b))).length),
  ((zp M hM (zi M (⟨e,he⟩,b)))[jY M (⟨e,he⟩,b)]'hp).1.1=e∧
  ((zp M hM (zi M (⟨e,he⟩,b)))[jY M (⟨e,he⟩,b)]'hp).2=b->
  ∃ h,(zp M hM (zi M (⟨e,he⟩,b)))[jY M (⟨e,he⟩,b)]'h=(⟨e,he⟩,b):=
  fun hp ⟨h1,h2⟩=>⟨hp,px (fx h1) h2⟩
 have dA:∀(P:Prop) [Decidable P],P∨¬P:=fun P=>Decidable.em P
 by_cases jW:e<17*M
 · let j:=e/17;have hj:e/17<M:=by omega
   set r:=e%17;have hr:r<17:=by omega
   have ff:17*j+r=e:=by omega
   have gP:(3*j)/3=j∧(3*j)%3=0:=⟨by omega,by omega⟩
   have gj:(3*j+1)/3=j∧(3*j+1)%3=1∧3*j+1≠0∧
    3*j+1≠3*M∧3*j+1≤3*M:=⟨by omega,by omega,by omega,by omega,by omega⟩
   have gA:(3*j+2)/3=j∧(3*j+2)%3=2∧3*j+2≠0∧
    3*j+2≠3*M∧3*j+2≤3*M:=⟨by omega,by omega,by omega,by omega,by omega⟩
   have gC:(3*j+3)/3=j+1∧(3*j+3)%3=0∧3*j+3≠0∧3*j+3≤3*M:=⟨by omega,by omega,by omega,by omega⟩
   have B:∀ a<4,¬(4*M+4+4*j+a≤3*M)∧¬(4*M+4+4*j+a≤4*M+1)∧4*M+4+4*j+a≠4*M+2∧
    4*M+4+4*j+a≠4*M+3∧(4*M+4+4*j+a-(4*M+4))/4=j∧
    (4*M+4+4*j+a-(4*M+4))%4=a:=by
    intro a ha;refine⟨by omega,by omega,by omega,by omega,?_,?_⟩
    · have G:4*M+4+4*j+a-(4*M+4)=a+j*4:=by omega
      rw[G,Bq _ _ (Bw 3),Bs ha,Ey]
    · have G:4*M+4+4*j+a-(4*M+4)=a+j*4:=by omega
      rw[G,Br,Ao ha]
   have o:=B 3 (by omega)
   have Vo:∀ k≤M,¬(3*M+1+k≤3*M)∧(3*M+1+k≤4*M+1)∧
      (3*M+1+k-(3*M+1)=k):=fun k hk=>⟨by omega,by omega,by omega⟩
   have I:j≠M:=by omega
   have d6:j+1≠0:=by omega
   have J:(3*j=0)↔(j=0):=by omega
   have Q:3*j≠3*M:=by omega
   have Z:3*j≤3*M:=by omega
   have O:(3*j+3=3*M)↔(j+1=M):=by omega
   have T:∀(k:ℕ) (hk:k<17),let dx:Fn (17*M+6)×Bool:=(zh M j k hj hk,b)
      ∃ h,(zp M hM (zi M dx))[jY M dx]'h=dx:=by
     intro k hk
     have U:∀(v:Fn (8*M+4)) (p:ℕ),zi M (zh M j k hj hk,b)=v->jY M (zh M j k hj hk,b)=p->
      (zp M hM v)[p]? =some (zh M j k hj hk,b)->
      ∃ h,(zp M hM (zi M (zh M j k hj hk,b)))[jY M (zh M j k hj hk,b)]'h=(zh M j k hj hk,b):=by
      intro v p hv hp hg;rw[hv,hp];exact List.getElem?_eq_some_iff.mp hg
     have dK:(zp M hM (zC M (3*j) (by omega)))=if Qs:j=0 then
         [(zh M 0 3 hM (by omega),true),(zr M 1 (by omega),true),
            (zh M 0 4 hM (by omega),false),(zh M 0 10 hM (by omega),false)]
        else [(zh M (j-1) 1 (by omega) (by omega),false),(zh M (j-1) 7 (by omega) (by omega),true),
            (zh M j 4 hj (by omega),false),(zh M j 10 hj (by omega),false),
            (zh M j 3 hj (by omega),true)]:=by
       have hc:∀(x:Fn (8*M+4)),x=zC M (3*j) (by omega)->x.1=3*j:=fun _ h=>cA Fin.val h
       clear hc;unfold zp
       by_cases Qs:j=0
       · have C:(zC M (3*j) (by omega)).1=0:=by dsimp[zC];rw[Qs]
         rw[Ed (by rw[C];omega),Ed C,Ed Qs]
       · have C:(zC M (3*j) (by omega)).1=3*j:=rfl;have bV:3*j≠0:=by omega
         simp only[C,Z,bV,Q,Qs,gP,↓reduceDIte]
     have f6:zp M hM (zC M (3*j+1) (by omega))=
        [(zh M j 2 hj (by omega),true),(zh M j 3 hj (by omega),false),
           (zh M j 9 hj (by omega),true)]:=by
       unfold zp;simp only[show(zC M (3*j+1) _).1=3*j+1 from rfl,gj,↓reduceDIte]
     have fG:zp M hM (zC M (3*j+2) (by omega))=
        [(zh M j 1 hj (by omega),true),(zh M j 2 hj (by omega),false),
           (zh M j 8 hj (by omega),false)]:=by
       unfold zp;simp only[show(zC M (3*j+2) _).1=3*j+2 from rfl,gA,↓reduceDIte]
     have fN:zp M hM (zC M (3*j+3) (by omega))=if l:j+1=M then
         [(zh M (M-1) 1 (by omega) (by omega),false),(zh M (M-1) 7 (by omega) (by omega),true),
            (zr M 0 (by omega),true),(zr M 2 (by omega),false)]
        else [(zh M j 1 hj (by omega),false),(zh M j 7 hj (by omega),true),
            (zh M (j+1) 4 (by omega) (by omega),false),
            (zh M (j+1) 10 (by omega) (by omega),false),
            (zh M (j+1) 3 (by omega) (by omega),true)]:=by
       by_cases l:j+1=M
       · have YT:(zC M (3*j+3) (by omega)).1=3*M:=by dsimp[zC];omega
         have QQ:(zC M (3*j+3) (by omega)).1≠0:=by rw[YT];omega
         have VD:j=M-1:=by omega
         unfold zp;rw[Ed (by rw[YT]),Ec QQ,Ed YT,Ed l]
       · have X:3*j+3≠3*M:=by omega
         unfold zp;simp only[show(zC M (3*j+3) _).1=3*j+3 from rfl,gC,X,l,↓reduceDIte];rfl
     have fs:zp M hM (zR M j (by omega))=if Qs:j=0 then
         [(zh M 0 0 hM (by omega),false),(zh M 0 5 hM (by omega),true),
            (zh M 0 4 hM (by omega),true),(zr M 3 (by omega),false)]
        else [(zh M (j-1) 0 (by omega) (by omega),true),
            (zh M j 0 hj (by omega),false),(zh M j 5 hj (by omega),true),
            (zh M j 4 hj (by omega),true),
            (zh M (j-1) 6 (by omega) (by omega),false)]:=by
       have H:=Vo j (by omega)
       unfold zp;simp only[show(zR M j _).1=3*M+1+j from rfl,H,I,↓reduceDIte]
     have Y:zp M hM (zR M (j+1) (by omega))=if l:j+1=M then
         [(zh M (M-1) 0 (by omega) (by omega),true),(zr M 4 (by omega),true),
            (zr M 0 (by omega),false),(zh M (M-1) 6 (by omega) (by omega),false)]
        else [(zh M j 0 hj (by omega),true),(zh M (j+1) 0 (by omega) (by omega),false),
            (zh M (j+1) 5 (by omega) (by omega),true),
            (zh M (j+1) 4 (by omega) (by omega),true),
            (zh M j 6 hj (by omega),false)]:=by
       have H:=Vo (j+1) (by omega)
       unfold zp;simp only[show(zR M (j+1) _).1=3*M+1+(j+1) from rfl,H,d6,↓reduceDIte]
       by_cases l:j+1=M
       · rw[Ed l,Ed l]
       · rw[Ec l,Ec l];simp only[show j+1-1=j by omega]
     have dX:zp M hM (zA M j 0 hj (by omega))=
        [(zh M j 5 hj (by omega),false),(zh M j 6 hj (by omega),true),
           (zh M j 11 hj (by omega),false),(zh M j 14 hj (by omega),true),
           (zh M j 13 hj (by omega),true)]:=by
       have hi:=B 0 (by omega);unfold zp;simp only[show(zA M j 0 hj _).1=4*M+4+4*j+0 from rfl,hi.1,
        hi.2.1,hi.2.2.1,hi.2.2.2.1,hi.2.2.2.2.1,hi.2.2.2.2.2,↓reduceDIte,↓reduceIte]
     have fr:zp M hM (zA M j 1 hj (by omega))=
        [(zh M j 7 hj (by omega),false),(zh M j 8 hj (by omega),true),
           (zh M j 12 hj (by omega),false),(zh M j 15 hj (by omega),true),
           (zh M j 11 hj (by omega),true)]:=by
       have hi:=B 1 (by omega);unfold zp;simp only[show(zA M j 1 hj _).1=4*M+4+4*j+1 from rfl,hi.1,
        hi.2.1,hi.2.2.1,hi.2.2.2.1,hi.2.2.2.2.1,hi.2.2.2.2.2,↓reduceDIte,↓reduceIte]
     have dE:zp M hM (zA M j 2 hj (by omega))=
        [(zh M j 9 hj (by omega),false),(zh M j 10 hj (by omega),true),
           (zh M j 13 hj (by omega),false),(zh M j 16 hj (by omega),true),
           (zh M j 12 hj (by omega),true)]:=by
       have hi:=B 2 (by omega);unfold zp;simp only[show(zA M j 2 hj _).1=4*M+4+4*j+2 from rfl,hi.1,
        hi.2.1,hi.2.2.1,hi.2.2.2.1,hi.2.2.2.2.1,hi.2.2.2.2.2,↓reduceDIte,↓reduceIte]
     have S:zp M hM (jh M j hj)=[(zh M j 14 hj (by omega),false),(zh M j 15 hj (by omega),false),
           (zh M j 16 hj (by omega),false)]:=by
       unfold zp;simp only[show(jh M j hj).1=4*M+4+4*j+3 from rfl,o.1,o.2.1,o.2.2.1,o.2.2.2.1,
        o.2.2.2.2.1,o.2.2.2.2.2,↓reduceDIte,↓reduceIte]
     have jb:∀(rx:ℕ) (hrx:rx<17) (q:Bool),(zp M hM (zi M (zh M j rx hj hrx,q)))[
         jY M (zh M j rx hj hrx,q)]? =some (zh M j rx hj hrx,q):=by
       intro rx hrx q
       rcases rx with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_<;>first|omega |(cases q<;>(
          dsimp only[zi,zu,jY];
          simp only[zm,zn,zl,Bool.false_eq_true,↓reduceDIte,↓reduceIte];
          first|rw[dK]|rw[f6]|rw[fG]|rw[fN]|rw[fs]|rw[Y]|rw[dX]|rw[fr]|rw[dE]|rw[S];
          first|rfl|(split_ifs<;>first|rfl |
           (dsimp only[List.getElem?_cons_zero,List.getElem?_cons_succ,zh];
            exact cA some (px (fx (by dsimp only;omega)) rfl)))))
     exact U _ _ rfl rfl (jb k hk b)
   have GI:(zh M j r hj hr,b)=((⟨e,he⟩,b):Fn (17*M+6)×Bool):=px (fx ff) rfl
   simpa only[GI] using T r hr
 · have Su:3*M≠0:=by omega
   have dH:M≠0:=by omega
   have RK:∀(k:ℕ) (hk:k<6),let dx:Fn (17*M+6)×Bool:=(zr M k hk,b)
    ∃ h,(zp M hM (zi M dx))[jY M dx]'h=dx:=by
    intro k hk;have YY:¬((zr M k hk).1<17*M):=by dsimp[zr];omega
    have Xa:(zr M k hk).1-17*M=k:=by dsimp[zr];omega
    have hg:(zp M hM (zi M (zr M k hk,b)))[jY M (zr M k hk,b)]? =some (zr M k hk,b):=by
     rcases k with _|_|_|_|_|_|_<;>first|omega |(cases b<;>dsimp only[zi,zu,jY]<;>
       rw[Ec YY,Ea YY,Xa]<;>
        simp[zp,zC,zR,jG,jP,Su,dH,show ¬(3*M+1≤3*M) by omega,show ¬(3*M+1+M≤3*M) by omega,
        show 3*M+1≤4*M+1 by omega,show 3*M+1+M≤4*M+1 by omega,
        show ¬(4*M+2≤3*M) by omega,show ¬(4*M+2≤4*M+1) by omega,
        show ¬(4*M+3≤3*M) by omega,show ¬(4*M+3≤4*M+1) by omega])
    exact List.getElem?_eq_some_iff.mp hg
   have GI:(zr M (e-17*M) (by omega),b)=((⟨e,he⟩,b):Fn (17*M+6)×Bool):=
     px (fx (by dsimp[zr];omega)) rfl
   simpa only[GI] using RK (e-17*M) (by omega)
private lemma q9 (M : ℕ) (hM : 1 ≤ M) :
 let P (x y:Fn (17*M+6)×Bool):Prop:=let dp:=dartRev (17*M+6) x
  (zg M hM (zP M dp))[(zE M dp+1)%(zg M hM (zP M dp)).length]? =some y
 (∀ a b c,P b a->P c b->P a c->∀ s (hs:s<[a,b,c].length),
   P ([a,b,c][(s+1)% [a,b,c].length]'(An _ (by simp))) ([a,b,c][s]'hs))∧
 (∀ a b c d,P b a->P c b->P d c->P a d->∀ s (hs:s<[a,b,c,d].length),
   P ([a,b,c,d][(s+1)% [a,b,c,d].length]'(An _ (by simp))) ([a,b,c,d][s]'hs))∧
 (∀ a b c d e,P b a->P c b->P d c->P e d->P a e->∀ s (hs:s<[a,b,c,d,e].length),
   P ([a,b,c,d,e][(s+1)% [a,b,c,d,e].length]'(An _ (by simp)))
     ([a,b,c,d,e][s]'hs)):=by
 refine⟨fun a b c h0 h1 h2 s hs=> ?_,fun a b c d h0 h1 h2 h3 s hs=> ?_,
  fun a b c d e h0 h1 h2 h3 h4 s hs=> ?_⟩
 · rcases s with _|_|_|s
   · exact h0
   · exact h1
   · simpa using h2
   · simp at hs;omega
 · rcases s with _|_|_|_|s
   · exact h0
   · exact h1
   · exact h2
   · simpa using h3
   · simp at hs;omega
 · rcases s with _|_|_|_|_|s
   · exact h0
   · exact h1
   · exact h2
   · exact h3
   · simpa using h4
   · simp at hs;omega
private lemma Qo (M : ℕ) (hM : 1 ≤ M) (j r : ℕ) (hj : j < M) (hr : r < 3)
 (h0 : ¬ (j = 0 ∧ r = 0)) (Qc : j - 1 < M) :
 let l:Ls (Fn (17*M+6)×Bool):=match r with
  | 0=>[(zh M (j-1) 1 Qc (by omega),false),(zh M (j-1) 7 Qc (by omega),true),
     (zh M j 4 hj (by omega),false),(zh M j 10 hj (by omega),false),
     (zh M j 3 hj (by omega),true)]
  | 1=>[(zh M j 2 hj (by omega),true),(zh M j 3 hj (by omega),false),
     (zh M j 9 hj (by omega),true)]
  | _=>[(zh M j 1 hj (by omega),true),(zh M j 2 hj (by omega),false),
     (zh M j 8 hj (by omega),false)]
 ∀ s (hs:s<l.length),let dp:=dartRev (17*M+6) (l[(s+1)%l.length]'(An _ (Ei (A2 _) hs)))
  (zg M hM (zP M dp))[(zE M dp+1)%
   (zg M hM (zP M dp)).length]? =some (l[s]'hs):=by
 obtain⟨h3,_,h5⟩:=q9 M hM
 have Qr:∀ q (hq:q<3),¬((z3 M q hq).1<9*M)∧(z3 M q hq).1-9*M=q:=
  fun _ _=>⟨by dsimp[z3];omega,by dsimp[z3];omega⟩
 intro l;rcases r with _|_|_|_
 · have bV:j≠0:=fun h=>h0 ⟨h,rfl⟩;have RN:j-1+1<M:=by omega
   have VD:j-1+1=j:=by omega
   apply h5<;>
    (dsimp only[dartRev,Equiv.coe_fn_mk,zP,zE];repeat(first|rw[A8]|rw[A9]);
     rw[Ed (zm M _ _ (by omega) _),Eb (zm M _ _ (by omega) _)];
     simp only[zn,zl];
     first
     | (rw[Ec bV,Ea bV];dsimp only[zg];rw[Ed (q5 M _ _ (by omega) _)];
        simp only[qS,qH,B2,B3];rfl)
        | (dsimp only[zg];rw[Ed (q5 M _ _ (by omega) _)];
           simp only[qS,qH,B2,B3];rfl)
        | (dsimp only[zg];rw[Ec (Qr _ _).1];simp only[(Qr _ _).2];
           have o:2+(3*(j-1)+2)+1<3*M+2:=by omega;
           rw[B4,Ao o,List.getElem?_eq_getElem (by rw[B4];exact o),B1];
           simp only[show 2+(3*(j-1)+2)+1≠0 by omega,show 2+(3*(j-1)+2)+1≠1 by omega,↓reduceIte,
             show 2+(3*(j-1)+2)+1-2=3*j by omega,
             zG,show 3*j/3=j by omega,show 3*j%3=0 by omega]))
 · apply h3<;>
    (dsimp only[dartRev,Equiv.coe_fn_mk,zP,zE];repeat(first|rw[A8]|rw[A9]);
     rw[Ed (zm M j _ hj _),Eb (zm M j _ hj _)];
     simp only[zn,zl];
     first
      | (dsimp only[zg];rw[Ed (q5 M j _ hj _)];simp only[qS,qH,B2,B3];rfl)
      | (dsimp only[zg];rw[Ec (Qr _ _).1];simp only[(Qr _ _).2];
         have o:2+3*j+1<3*M+2:=by omega;
         rw[B4,Ao o,List.getElem?_eq_getElem (by rw[B4];exact o),B1];
         simp only[show 2+3*j+1≠0 by omega,show 2+3*j+1≠1 by omega,↓reduceIte,
         show 2+3*j+1-2=3*j+1 by omega,
         zG,show(3*j+1)/3=j by omega,show(3*j+1)%3=1 by omega]))
 · apply h3<;>
    (dsimp only[dartRev,Equiv.coe_fn_mk,zP,zE];repeat(first|rw[A8]|rw[A9]);
     rw[Ed (zm M j _ hj _),Eb (zm M j _ hj _)];
     simp only[zn,zl];
     first
      | (dsimp only[zg];rw[Ed (q5 M j _ hj _)];simp only[qS,qH,B2,B3];rfl)
      | (dsimp only[zg];rw[Ec (Qr _ _).1];simp only[(Qr _ _).2];
         have o:2+(3*j+1)+1<3*M+2:=by omega;
         rw[B4,Ao o,List.getElem?_eq_getElem (by rw[B4];exact o),B1];
         simp only[show 2+(3*j+1)+1≠0 by omega,show 2+(3*j+1)+1≠1 by omega,↓reduceIte,
         show 2+(3*j+1)+1-2=3*j+2 by omega,
         zG,show(3*j+2)/3=j by omega,show(3*j+2)%3=2 by omega]))
 · omega
private lemma yX (M : ℕ) (hM : 1 ≤ M) (j a : ℕ) (hj : j < M) (ha : a < 4) :
 let c:=fun(r:ℕ) (hr:r<17)=>zh M j r hj hr
 let l:Ls (Fn (17*M+6)×Bool):=match a with
  | 0=>[(c 5 (by omega),false),(c 6 (by omega),true),(c 11 (by omega),false),
     (c 14 (by omega),true),(c 13 (by omega),true)]
  | 1=>[(c 7 (by omega),false),(c 8 (by omega),true),(c 12 (by omega),false),
     (c 15 (by omega),true),(c 11 (by omega),true)]
  | 2=>[(c 9 (by omega),false),(c 10 (by omega),true),(c 13 (by omega),false),
     (c 16 (by omega),true),(c 12 (by omega),true)]
  | _=>[(c 14 (by omega),false),(c 15 (by omega),false),(c 16 (by omega),false)]
 ∀ s (hs:s<l.length),let dp:=dartRev (17*M+6) (l[(s+1)%l.length]'(An _ (Ei (A2 _) hs)))
  (zg M hM (zP M dp))[(zE M dp+1)%
   (zg M hM (zP M dp)).length]? =some (l[s]'hs):=by
 obtain⟨h3,_,h5⟩:=q9 M hM
 have UO:∀(r:ℕ) (hr:r<17) (b:Bool) (y:Fn (17*M+6)×Bool),(let d:=(zh M j r hj hr,!b)
   (zg M hM (zP M d))[(zE M d+1)%(zg M hM (zP M d)).length]? =some y)->
  let dp:=dartRev (17*M+6) (zh M j r hj hr,b)
  (zg M hM (zP M dp))[(zE M dp+1)%(zg M hM (zP M dp)).length]? =some y:=
  fun _ _ _ _ h=>h
 have ji:∀(r:ℕ) (hr:r<17) (b:Bool),(zh M j r hj hr).1<17*M∧(zh M j r hj hr).1/17=j∧
   (zh M j r hj hr).1%17=r:=
  fun r hr _=>⟨zm M j r hj hr,zn M j r hj hr,zl M j r hj hr⟩
 clear UO ji;intro c l;rcases a with _|_|_|_|_
 · apply h5<;>
    (dsimp only[dartRev,Equiv.coe_fn_mk,c,zP,zE];repeat(first|rw[A8]|rw[A9]);
     rw[Ed (zm M j _ hj _),Eb (zm M j _ hj _)];
     simp only[zn,zl];dsimp only[zg];rw[Ed (q5 M j _ hj _)];simp only[qS,qH,B2,B3];rfl)
 · apply h5<;>
    (dsimp only[dartRev,Equiv.coe_fn_mk,c,zP,zE];repeat(first|rw[A8]|rw[A9]);
     rw[Ed (zm M j _ hj _),Eb (zm M j _ hj _)];
     simp only[zn,zl];dsimp only[zg];rw[Ed (q5 M j _ hj _)];simp only[qS,qH,B2,B3];rfl)
 · apply h5<;>
    (dsimp only[dartRev,Equiv.coe_fn_mk,c,zP,zE];repeat(first|rw[A8]|rw[A9]);
     rw[Ed (zm M j _ hj _),Eb (zm M j _ hj _)];
     simp only[zn,zl];dsimp only[zg];rw[Ed (q5 M j _ hj _)];simp only[qS,qH,B2,B3];rfl)
 · apply h3<;>
    (dsimp only[dartRev,Equiv.coe_fn_mk,c,zP,zE];repeat(first|rw[A8]|rw[A9]);
     rw[Ed (zm M j _ hj _),Eb (zm M j _ hj _)];
     simp only[zn,zl];dsimp only[zg];rw[Ed (q5 M j _ hj _)];simp only[qS,qH,B2,B3];rfl)
 · omega
private lemma Wy (M : ℕ) (hM : 1 ≤ M) (j : ℕ) (hj : j < M) (Qs : j ≠ 0) (Qc : j - 1 < M) :
 let l:Ls (Fn (17*M+6)×Bool):=[(zh M (j-1) 0 Qc (by omega),true),(zh M j 0 hj (by omega),false),
     (zh M j 5 hj (by omega),true),(zh M j 4 hj (by omega),true),
     (zh M (j-1) 6 Qc (by omega),false)]
 ∀ s (hs:s<l.length),let dp:=dartRev (17*M+6) (l[(s+1)%l.length]'(An _ (Ei (A2 _) hs)))
  (zg M hM (zP M dp))[(zE M dp+1)%
   (zg M hM (zP M dp)).length]? =some (l[s]'hs):=by
 obtain⟨_,_,h5⟩:=q9 M hM
 have o:¬((z3 M 1 (by omega)).1<9*M)∧(z3 M 1 (by omega)).1-9*M=1:=
   ⟨by dsimp[z3];omega,by dsimp[z3];omega⟩
 have RN:j-1+1<M:=by omega
 have VD:j-1+1=j:=by omega
 intro l;apply h5<;>
   (dsimp only[dartRev,Equiv.coe_fn_mk,zP,zE];repeat(first|rw[A8]|rw[A9]);
    rw[Ed (zm M _ _ (by omega) _),Eb (zm M _ _ (by omega) _)];
    simp only[zn,zl];
    first
    | (dsimp only[zg];rw[Ed (q5 M _ _ (by omega) _)];
       simp only[qS,qH,B2,B3];
       first|rfl|(dsimp only[qM];rw[Ed RN];simp only[VD];rfl))
       | (dsimp only[zg];rw[Ec o.1];simp only[o.2];
          have hk:2+(M-1-j)+1<M+2:=by omega;
          rw[B4,Ao hk,List.getElem?_eq_getElem (by rw[B4];exact hk),B1];
          dsimp only;rw[Ea (by omega),Ea (by omega)];
          exact cA some (px (fx (by dsimp[zh];omega)) rfl)))
private lemma Xp (M : ℕ) (hM : 1 ≤ M) (z9 : ∀ o : Op (Fn (9 * M + 3)), 0 < (zg M hM o).length)
 (jM : ∀ v : Fn (8 * M + 4), 3 ≤ (zp M hM v).length)
 (v : Fn (8 * M + 4)) (hT : ¬ v.1 ≤ 3 * M) (hB : ¬ v.1 ≤ 4 * M + 1)
 (i : ℕ) (hi : i < (zp M hM v).length) :
 let dp:=dartRev (17*M+6) ((zp M hM v)[(i+1)%(zp M hM v).length]'(An _ (by have:=jM v;omega)))
 (zg M hM (zP M dp))[(zE M dp+1)%
  (zg M hM (zP M dp)).length]'(An _ (z9 _))=(zp M hM v)[i]'hi:=by
 have jX:∀(l:Ls (Fn (17*M+6)×Bool)),(∀ s (hs:s<l.length),
   let dp:=dartRev (17*M+6) (l[(s+1)%l.length]'(An _ (Ei (A2 _) hs)))
   (zg M hM (zP M dp))[(zE M dp+1)% (zg M hM (zP M dp)).length]? =some (l[s]'hs))->
  zp M hM v=l->∀ s (hs:s<(zp M hM v).length),
   let dp:=dartRev (17*M+6) ((zp M hM v)[(s+1)%(zp M hM v).length]'(An _ (by have:=jM v;omega)))
   (zg M hM (zP M dp))[(zE M dp+1)%
    (zg M hM (zP M dp)).length]'(An _ (z9 _))=(zp M hM v)[s]'hs:=by
  rintro _ H rfl s hs;have h:=H s hs;dsimp only at h ⊢
  rw[List.getElem?_eq_getElem (An _ (z9 _))] at h;exact Au h
 obtain⟨h3,_,_⟩:=q9 M hM
 have Ql:∀ r (hr:r<6),¬((zr M r hr).1<17*M)∧(zr M r hr).1-17*M=r:=
  fun _ _=>⟨by dsimp[zr];omega,by dsimp[zr];omega⟩
 have Qr:∀ q (hq:q<3),¬((z3 M q hq).1<9*M)∧(z3 M q hq).1-9*M=q:=
  fun _ _=>⟨by dsimp[z3];omega,by dsimp[z3];omega⟩
 have YP:∀ k (hk:k<3*M+2),
  (zg M hM (some (z3 M 0 (by omega))))[k%(zg M hM (some (z3 M 0 (by omega)))).length]? =
    some (if k=0 then(zr M 2 (by omega),false) else if k=1 then(zr M 1 (by omega),false)
       else zG M (k-2) (by omega)):=by
  intro k hk;dsimp only[zg];rw[Ec (Qr 0 _).1];simp only[(Qr 0 _).2]
  rw[B4,Ao hk,List.getElem?_eq_getElem (by rw[B4];exact hk),B1]
 have Y2:∀ k (hk:k<M+2),
  (zg M hM (some (z3 M 1 (by omega))))[k%(zg M hM (some (z3 M 1 (by omega)))).length]? =
    some (if k=0 then(zr M 3 (by omega),false) else if k=1 then(zr M 4 (by omega),false)
       else(zh M (M-1-(k-2)) 0 (by omega) (by omega),true)):=by
  intro k hk;dsimp only[zg];rw[Ec (Qr 1 _).1];simp only[(Qr 1 _).2]
  rw[B4,Ao hk,List.getElem?_eq_getElem (by rw[B4];exact hk),B1]
 have JE:∀ k (hk:k<4),
  (zg M hM (some (z3 M 2 (by omega))))[k%(zg M hM (some (z3 M 2 (by omega)))).length]? =
    ([(zr M 1 (by omega),true),(zr M 5 (by omega),false),
      (zr M 3 (by omega),true),(zh M 0 4 (by omega) (by omega),true)])[k]? :=by
  intro k hk;dsimp only[zg];rw[Ec (Qr 2 _).1];simp only[(Qr 2 _).2];change _[k%4]? =_;rw[Ao hk]
 by_cases hP:v.1=4*M+2
 · refine jX _ ?_ (by conv_lhs=>dsimp only[zp];rw[Ec hT,Ec hB,Eb hP]) i hi;apply h3<;>
    (dsimp only[dartRev,Equiv.coe_fn_mk,zP,zE];repeat(first|rw[A8]|rw[A9]);
     rw[Ec (Ql _ _).1,Ea (Ql _ _).1];simp only[(Ql _ _).2];
     first|rfl|(dsimp only[zg,List.length_cons,
      List.length_nil];rfl)|(rw[JE _ (by omega)];rfl)|(rw[YP _ (by omega)];rfl))
 by_cases hQ:v.1=4*M+3
 · refine jX _ ?_ (by conv_lhs=>dsimp only[zp];rw[Ec hT,Ec hB,Ea hP,Ed hQ]) i hi;apply h3<;>
    (dsimp only[dartRev,Equiv.coe_fn_mk,zP,zE];repeat(first|rw[A8]|rw[A9]);
     rw[Ec (Ql _ _).1,Ea (Ql _ _).1];simp only[(Ql _ _).2];
     first|(dsimp only[zg,List.length_cons,
      List.length_nil];rfl)|(rw[JE _ (by omega)];rfl)|(rw[Y2 _ (by omega)];rfl))
 have hj:(v.1-(4*M+4))/4<M:=by have:=v.2;omega
 have B:(v.1-(4*M+4))%4<4:=by omega
 rcases hr:(v.1-(4*M+4))%4 with _|_|_|_|_
 · exact jX _ (yX M hM _ 0 hj (by omega)) (by
    (conv_lhs=>dsimp only[zp];rw[Ec hT,Ec hB,Ea hP,Ec hQ];simp only[hr])
    rfl) i hi
 · exact jX _ (yX M hM _ 1 hj (by omega)) (by
    (conv_lhs=>dsimp only[zp];rw[Ec hT,Ec hB,Ea hP,Ec hQ];simp only[hr])
    rfl) i hi
 · exact jX _ (yX M hM _ 2 hj (by omega)) (by
    (conv_lhs=>dsimp only[zp];rw[Ec hT,Ec hB,Ea hP,Ec hQ];simp only[hr])
    rfl) i hi
 · exact jX _ (yX M hM _ 3 hj (by omega)) (by
    (conv_lhs=>dsimp only[zp];rw[Ec hT,Ec hB,Ea hP,Ec hQ];simp only[hr])
    rfl) i hi
 · omega
private lemma ZR (M : ℕ) (hM : 1 ≤ M) (z9 : ∀ o : Op (Fn (9 * M + 3)), 0 < (zg M hM o).length)
 (jM : ∀ v : Fn (8 * M + 4), 3 ≤ (zp M hM v).length)
 (v : Fn (8 * M + 4)) (hT : ¬ v.1 ≤ 3 * M) (i : ℕ) (hi : i < (zp M hM v).length) :
 let dp:=dartRev (17*M+6) ((zp M hM v)[(i+1)%(zp M hM v).length]'(An _ (by have:=jM v;omega)))
 (zg M hM (zP M dp))[(zE M dp+1)%
  (zg M hM (zP M dp)).length]'(An _ (z9 _))=(zp M hM v)[i]'hi:=by
 have jX:∀(l:Ls (Fn (17*M+6)×Bool)),(∀ s (hs:s<l.length),
   let dp:=dartRev (17*M+6) (l[(s+1)%l.length]'(An _ (Ei (A2 _) hs)))
   (zg M hM (zP M dp))[(zE M dp+1)% (zg M hM (zP M dp)).length]? =some (l[s]'hs))->
  zp M hM v=l->∀ s (hs:s<(zp M hM v).length),
   let dp:=dartRev (17*M+6) ((zp M hM v)[(s+1)%(zp M hM v).length]'(An _ (by have:=jM v;omega)))
   (zg M hM (zP M dp))[(zE M dp+1)%
    (zg M hM (zP M dp)).length]'(An _ (z9 _))=(zp M hM v)[s]'hs:=by
  rintro _ H rfl s hs;have h:=H s hs;dsimp only at h ⊢
  rw[List.getElem?_eq_getElem (An _ (z9 _))] at h;exact Au h
 obtain⟨_,h4,_⟩:=q9 M hM
 have Ql:∀ r (hr:r<6),¬((zr M r hr).1<17*M)∧(zr M r hr).1-17*M=r:=
  fun _ _=>⟨by clear hi;dsimp[zr];omega,by clear hi;dsimp[zr];omega⟩
 have Qr:∀ q (hq:q<3),¬((z3 M q hq).1<9*M)∧(z3 M q hq).1-9*M=q:=
  fun _ _=>⟨by clear hi;dsimp[z3];omega,by clear hi;dsimp[z3];omega⟩
 have yO:M-1<M:=by clear hi;omega
 have KM:¬(M-1+1<M):=by clear hi;omega
 have Y2:∀ k (hk:k<M+2),
  (zg M hM (some (z3 M 1 (by omega))))[k%(zg M hM (some (z3 M 1 (by omega)))).length]? =
    some (if k=0 then(zr M 3 (by omega),false) else if k=1 then(zr M 4 (by omega),false)
       else(zh M (M-1-(k-2)) 0 (by omega) (by omega),true)):=by
  clear hi;intro k hk;dsimp only[zg];rw[Ec (Qr 1 _).1];simp only[(Qr 1 _).2]
  rw[B4,Ao hk,List.getElem?_eq_getElem (by rw[B4];exact hk),B1]
 have B:∀ k,k=M+2->
  (zg M hM (some (z3 M 1 (by omega))))[k%(zg M hM (some (z3 M 1 (by omega)))).length]? =
    some (zr M 3 (by omega),false):=by
  clear hi;rintro _ rfl;dsimp only[zg];rw[Ec (Qr 1 _).1];simp only[(Qr 1 _).2]
  rw[B4,A3,List.getElem?_eq_getElem (by rw[B4];omega),B1];simp
 have JE:∀ k (hk:k<4),
  (zg M hM (some (z3 M 2 (by omega))))[k%(zg M hM (some (z3 M 2 (by omega)))).length]? =
    ([(zr M 1 (by omega),true),(zr M 5 (by omega),false),
      (zr M 3 (by omega),true),(zh M 0 4 (by omega) (by omega),true)])[k]? :=by
  clear hi;intro k hk;dsimp only[zg];rw[Ec (Qr 2 _).1];simp only[(Qr 2 _).2]
  change _[k%4]? =_;rw[Ao hk]
 have yZ :
  (zg M hM (some (z3 M 2 (by omega))))[4%(zg M hM (some (z3 M 2 (by omega)))).length]? =
    some (zr M 1 (by omega),true):=by
  clear hi;dsimp only[zg];rw[Ec (Qr 2 _).1];simp only[(Qr 2 _).2,B2,B3];rfl
 by_cases hB:v.1≤4*M+1
 · by_cases Qs:v.1-(3*M+1)=0
   · refine jX _ ?_ (by conv_lhs=>dsimp only[zp];rw[Ec hT,Ed hB,Ed Qs]) i hi;apply h4<;>
      (dsimp only[dartRev,Equiv.coe_fn_mk,zP,zE];repeat(first|rw[A8]|rw[A9]);
       first
     | (rw[Ed (zm M 0 _ hM _),Eb (zm M 0 _ hM _)];
        simp only[zn,zl])
        | (rw[Ec (Ql _ _).1,Ea (Ql _ _).1];simp only[(Ql _ _).2]);
       first
        | (dsimp only[zg];rw[Ed (q5 M 0 _ hM _)];simp only[qS,qH,B2,B3];rfl)
        | exact yZ
        | (rw[JE _ (by omega)];rfl)
        | exact B _ (by omega))
   by_cases Ko:v.1-(3*M+1)=M
   · refine jX _ ?_ (by conv_lhs=>dsimp only[zp];rw[Ec hT,Ed hB,Ec Qs,Ed Ko]) i hi;apply h4<;>
      (dsimp only[dartRev,Equiv.coe_fn_mk,zP,zE];repeat(first|rw[A8]|rw[A9]);
       first
        | (rw[Ed (zm M (M-1) _ yO _),Eb (zm M (M-1) _ yO _)];simp only[zn,zl])
        | (rw[Ec (Ql _ _).1,Ea (Ql _ _).1];simp only[(Ql _ _).2]);
       first
        | rfl
        | (dsimp only[zg];rw[Ed (q5 M (M-1) _ yO _)];
           simp only[qS,qH,B2,B3];
           first|rfl|(dsimp only[qM];rw[Ec KM];rfl))
        | (rw[Y2 _ (by omega)];simp))
   have h0:=Wy M hM (v.1-(3*M+1)) (by omega) Qs (by omega)
   exact jX _ h0 (by
     conv_lhs=>dsimp only[zp];rw[Ec hT,Ed hB,Ec Qs,Ec Ko]) i hi
 exact Xp M hM z9 jM v hT hB i hi
private lemma Vb (M : ℕ) (hM : 1 ≤ M) (z9 : ∀ o : Op (Fn (9 * M + 3)), 0 < (zg M hM o).length)
 (jM : ∀ v : Fn (8 * M + 4), 3 ≤ (zp M hM v).length)
 (v : Fn (8 * M + 4)) :∀(i:ℕ) (hi:i< (zp M hM v).length),
 let dp:=dartRev (17*M+6) ((zp M hM v)[(i+1)%(zp M hM v).length]'(An _ (by have:=jM v;omega)))
 (zg M hM (zP M dp))[(zE M dp+1)%
  (zg M hM (zP M dp)).length]'(An _ (z9 _))=(zp M hM v)[i]'hi:=by
 by_cases hT:v.1≤3*M
 · have jX:∀(l:Ls (Fn (17*M+6)×Bool)),(∀ s (hs:s<l.length),
     let dp:=dartRev (17*M+6) (l[(s+1)%l.length]'(An _ (Ei (A2 _) hs)))
     (zg M hM (zP M dp))[(zE M dp+1)% (zg M hM (zP M dp)).length]? =some (l[s]'hs))->
    zp M hM v=l->∀ s (hs:s<(zp M hM v).length),
     let dp:=dartRev (17*M+6) ((zp M hM v)[(s+1)%(zp M hM v).length]'(An _ (by have:=jM v;omega)))
     (zg M hM (zP M dp))[(zE M dp+1)%
      (zg M hM (zP M dp)).length]'(An _ (z9 _))=(zp M hM v)[s]'hs:=by
    rintro _ H rfl s hs;have h:=H s hs;dsimp only at h ⊢
    rw[List.getElem?_eq_getElem (An _ (z9 _))] at h;exact Au h
   obtain⟨_,h4,_⟩:=q9 M hM
   have Ql:∀ r (hr:r<6),¬((zr M r hr).1<17*M)∧(zr M r hr).1-17*M=r:=
    fun _ _=>⟨by dsimp[zr];omega,by dsimp[zr];omega⟩
   have Qr:∀ q (hq:q<3),¬((z3 M q hq).1<9*M)∧(z3 M q hq).1-9*M=q:=
    fun _ _=>⟨by dsimp[z3];omega,by dsimp[z3];omega⟩
   have yO:M-1<M:=by omega
   have KM:¬(M-1+1<M):=by omega
   have YP:∀ k (hk:k<3*M+2),
    (zg M hM (some (z3 M 0 (by omega))))[k%(zg M hM (some (z3 M 0 (by omega)))).length]? =
      some (if k=0 then(zr M 2 (by omega),false) else if k=1 then(zr M 1 (by omega),false)
         else zG M (k-2) (by omega)):=by
    intro k hk;dsimp only[zg];rw[Ec (Qr 0 _).1];simp only[(Qr 0 _).2]
    rw[B4,Ao hk,List.getElem?_eq_getElem (by rw[B4];exact hk),B1]
   have B:∀ k,k=3*M+2->
    (zg M hM (some (z3 M 0 (by omega))))[k%(zg M hM (some (z3 M 0 (by omega)))).length]? =
      some (zr M 2 (by omega),false):=by
    rintro _ rfl;dsimp only[zg];rw[Ec (Qr 0 _).1];simp only[(Qr 0 _).2]
    rw[B4,A3,List.getElem?_eq_getElem (by rw[B4];omega),B1];simp
   have JE:∀ k (hk:k<4),
    (zg M hM (some (z3 M 2 (by omega))))[k%(zg M hM (some (z3 M 2 (by omega)))).length]? =
      ([(zr M 1 (by omega),true),(zr M 5 (by omega),false),
        (zr M 3 (by omega),true),(zh M 0 4 (by omega) (by omega),true)])[k]? :=by
    intro k hk;dsimp only[zg];rw[Ec (Qr 2 _).1];simp only[(Qr 2 _).2];change _[k%4]? =_;rw[Ao hk]
   have yZ :
    (zg M hM (some (z3 M 2 (by omega))))[4%(zg M hM (some (z3 M 2 (by omega)))).length]? =
      some (zr M 1 (by omega),true):=by
    dsimp only[zg];rw[Ec (Qr 2 _).1];simp only[(Qr 2 _).2,B2,B3];rfl
   intro i hi;by_cases Ve:v.1=0
   · refine jX _ ?_ (by conv_lhs=>dsimp only[zp];rw[Ed hT,Ed Ve]) i hi;apply h4<;>
      (dsimp only[dartRev,Equiv.coe_fn_mk,zP,zE];repeat(first|rw[A8]|rw[A9]);
       first
        | (rw[Ed (zm M 0 _ hM _),Eb (zm M 0 _ hM _)];simp only[zn,zl])
        | (rw[Ec (Ql _ _).1,Ea (Ql _ _).1];simp only[(Ql _ _).2]);
       first
        | (dsimp only[zg];rw[Ed (q5 M 0 _ hM _)];simp only[qS,qH,B2,B3];rfl)
        | exact yZ
        | (rw[YP _ (by omega)];simp[zG]))
   by_cases U5:v.1=3*M
   · refine jX _ ?_ (by conv_lhs=>dsimp only[zp];rw[Ed hT,Ec Ve,Ed U5]) i hi;apply h4<;>
      (dsimp only[dartRev,Equiv.coe_fn_mk,zP,zE];repeat(first|rw[A8]|rw[A9]);
       first
        | (rw[Ed (zm M (M-1) _ yO _),Eb (zm M (M-1) _ yO _)];simp only[zn,zl])
        | (rw[Ec (Ql _ _).1,
          Ea (Ql _ _).1];simp only[(Ql _ _).2];first|rw[Ed (show 0<M by omega)] | skip);
       first
        | rfl
        | (dsimp only[zg];rw[Ed (q5 M (M-1) _ yO _)];
           simp only[qS,qH,B2,B3];
           rfl)
        | exact B _ (by omega))
   have bS:v.1%3<3:=by omega
   rcases hr:v.1%3 with _|_|_|_
   · exact jX _ (Qo M hM (v.1/3) 0 (by omega) (by omega) (by omega) (by omega)) (by
      (conv_lhs=>dsimp only[zp];rw[Ed hT,Ec Ve,Ec U5];simp only[hr]);rfl) i hi
   · exact jX _ (Qo M hM (v.1/3) 1 (by omega) (by omega) (by omega) (by omega)) (by
      (conv_lhs=>dsimp only[zp];rw[Ed hT,Ec Ve,Ec U5];simp only[hr]);rfl) i hi
   · exact jX _ (Qo M hM (v.1/3) 2 (by omega) (by omega) (by omega) (by omega)) (by
      (conv_lhs=>dsimp only[zp];rw[Ed hT,Ec Ve,Ec U5];simp only[hr]);rfl) i hi
   · omega
 · exact fun i hi=>ZR M hM z9 jM v hT i hi
private lemma Zq (M : ℕ) (hM : 1 ≤ M) (d : Fn (17 * M + 6) × Bool) :
 ∃ h:zE M d<(zg M hM (zP M d)).length,(zg M hM (zP M d))[zE M d]'h=d:=by
 rcases d with⟨⟨e,he⟩,b⟩
 by_cases jW:e<17*M
 · let j:=e/17;have hj:e/17<M:=by omega
   set r:=e%17;have hr:r<17:=by omega
   have ff:17*j+r=e:=by omega
   have ZA:∀(hp:zE M (⟨e,he⟩,b)<(zg M hM (zP M (⟨e,he⟩,b))).length),
    ((zg M hM (zP M (⟨e,he⟩,b)))[zE M (⟨e,he⟩,b)]'hp).1.1=e∧
    ((zg M hM (zP M (⟨e,he⟩,b)))[zE M (⟨e,he⟩,b)]'hp).2=b->
    ∃ h,(zg M hM (zP M (⟨e,he⟩,b)))[zE M (⟨e,he⟩,b)]'h=(⟨e,he⟩,b):=
    fun hp ⟨h1,h2⟩=>⟨hp,px (fx h1) h2⟩
   have jb:∀(rx:ℕ) (hrx:rx<17) (C:¬(rx=4∧b=true)),let dx:Fn (17*M+6)×Bool:=(zh M j rx hj hrx,b)
    ∃ h,(zg M hM (zP M dx))[zE M dx]'h=dx:=by
    intro rx hrx C
    have O:∀(dx:Fn (17*M+6)×Bool) (hp:zE M dx<(zg M hM (zP M dx)).length),
     ((zg M hM (zP M dx))[zE M dx]'hp).1.1=dx.1.1∧
     ((zg M hM (zP M dx))[zE M dx]'hp).2=dx.2->
     ∃ h,(zg M hM (zP M dx))[zE M dx]'h=dx:=
     fun _ hp ⟨h1,h2⟩=>⟨hp,px (fx h1) h2⟩
    have Rx:∀ q (hq:q<9),(zg M hM (some (qs M j q hj hq)))=
     zg M hM (some ⟨9*j+q,by omega⟩):=fun _ _=>rfl
    clear Rx;have I:∀ a (ha:a<3),(3*j+a)/3=j∧(3*j+a)%3=a:=fun _ _=>⟨by omega,by omega⟩
    have o:∀ q (hq:q<3),¬((z3 M q hq).1<9*M):=fun _ _=>by dsimp[z3];omega
    have B:∀ q (hq:q<3),(z3 M q hq).1-9*M=q:=fun _ _=>by dsimp[z3];omega
    have KB:∀(k:ℕ) (hk:k<17) (bb:Bool),(k≠0∨bb=false)->(k≠1∨bb=false)->(k≠2∨bb=false)->
     (k≠3∨bb=false)->(k≠4∨bb=false)->
     ∃ h,(zg M hM (zP M (zh M j k hj hk,bb)))[zE M (zh M j k hj hk,bb)]'h=(zh M j k hj hk,bb):=by
     intro k hk bb h0 h1 h2 h3 h4
     have fw:∀(p q:ℕ) (hq:q<9) (hp:p<(zg M hM (some (qs M j q hj hq))).length),
      zP M (zh M j k hj hk,bb)=some (qs M j q hj hq)->
      zE M (zh M j k hj hk,bb)=p->
      (zg M hM (some (qs M j q hj hq)))[p]'hp=(zh M j k hj hk,bb)->
      ∃ h,(zg M hM (zP M (zh M j k hj hk,bb)))[zE M (zh M j k hj hk,bb)]'h=(zh M j k hj hk,bb):=by
      intro p q hq hp ji Qj jR;refine⟨by rw[ji,Qj];exact hp,?_⟩
      simpa only[ji,Qj] using jR
     have Q:∀ q (hq:q<9),(zg M hM (some (qs M j q hj hq)))=match q with
      | 0=>[(zh M j 0 hj (by omega),false),(zh M j 6 hj (by omega),false),(zh M j 5 hj (by omega),
        false)]
      | 1=>[(zh M j 1 hj (by omega),false),(zh M j 8 hj (by omega),false),(zh M j 7 hj (by omega),
        false)]
      | 2=>[(zh M j 3 hj (by omega),false),(zh M j 10 hj (by omega),false),(zh M j 9 hj (by omega),
        false)]
      | 3=>[qM M j hj,(zh M j 7 hj (by omega),true),(zh M j 11 hj (by omega),true),
        (zh M j 6 hj (by omega),true)]
      | 4=>[(zh M j 2 hj (by omega),false),(zh M j 9 hj (by omega),true),(zh M j 12 hj (by omega),
        true),(zh M j 8 hj (by omega),true)]
      | 5=>[(zh M j 4 hj (by omega),false),(zh M j 5 hj (by omega),true),(zh M j 13 hj (by omega),
        true),(zh M j 10 hj (by omega),true)]
      | 6=>[(zh M j 14 hj (by omega),false),(zh M j 11 hj (by omega),false),
        (zh M j 15 hj (by omega),true)]
      | 7=>[(zh M j 15 hj (by omega),false),(zh M j 12 hj (by omega),false),
        (zh M j 16 hj (by omega),true)]
      | _=>[(zh M j 16 hj (by omega),false),(zh M j 13 hj (by omega),false),
        (zh M j 14 hj (by omega),true)]:=by
      intro q hq;rcases q with _|_|_|_|_|_|_|_|_|_<;>first|omega|simp only[zg,q5,qS,qH,↓reduceDIte]
     have bE:∀(q:ℕ) (hq:q<9),zP M (zh M j k hj hk,bb)=some (qs M j q hj hq)->
      (zg M hM (some (qs M j q hj hq)))[zE M (zh M j k hj hk,bb)]? =some (zh M j k hj hk,bb)->
      ∃ h,(zg M hM (zP M (zh M j k hj hk,bb)))[zE M (zh M j k hj hk,bb)]'h=(zh M j k hj hk,bb):=by
      intro q hq ji jR;obtain⟨hp,hv⟩:=List.getElem?_eq_some_iff.mp jR;exact fw _ q hq hp ji rfl hv
     have l:∀{P:Prop} {x:ℕ},(x≠x∨true=false)->P:=by
      intro _ _ h;exact h.elim (fun h=>Ez rfl h) Bool.noConfusion
     let cq:ℕ->Bool->ℕ:=fun x c=>match x,c with
      | 0,false=>0|1,false=>1|2,false=>4|3,false=>2|4,false=>5
      | 5,false=>0|5,true=>5|6,false=>0|6,true=>3| 7,false=>1|7,true=>3|8,false=>1|8,true=>4
      | 9,false=>2|9,true=>4|10,false=>2|10,true=>5| 11,false=>6|11,true=>3|12,false=>7|12,true=>4
      | 13,false=>8|13,true=>5|14,false=>6|14,true=>8
      | 15,false=>7|15,true=>6|16,false=>8|16,true=>7|_,_=>0
     have J:cq k bb<9:=by
      rcases k with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_<;>cases bb<;>exact Nat.lt_of_sub_eq_succ rfl
     have JD:zP M (zh M j k hj hk,bb)=some (qs M j (cq k bb) hj J):=by
      dsimp only[zP];rw[Ed (zm M j k hj hk)];simp only[zn,zl]
      rcases k with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_<;>cases bb<;>first
        | omega|exact cA some (fx rfl)
        | exact l h0|exact l h1|exact l h2|exact l h3|exact l h4
     refine bE (cq k bb) J JD ?_;rw[Q (cq k bb) J];dsimp only[zE];rw[Eb (zm M j k hj hk),zl]
     by_cases a4:k<9
     · rcases k with _|_|_|_|_|_|_|_|_|_<;>cases bb<;>first
         | omega|rfl|exact l h0|exact l h1|exact l h2
         | exact l h3|exact l h4
     · revert J JD;rcases k with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_
       all_goals intro _ _;first|omega|(cases bb<;>rfl)
    by_cases G:rx<5∧b=true
    · rcases G with⟨a3,rfl⟩
      have Z:M-1-(M-1-j)=j:=by omega
      have U:(3*j)/3=j:=by omega
      have S:(3*j)%3=0:=by omega
      rcases rx with _|_|_|_|_|_
      · have Qj:zE M (zh M j 0 hj hrx,true)=2+(M-1-j):=by
         dsimp only[zE];rw[Eb (zm M j 0 hj hrx),zn,zl];rfl
        have ji:zP M (zh M j 0 hj hrx,true)=some (z3 M 1 (by omega)):=by
          dsimp only[zP];rw[Ed (zm M j 0 hj hrx),zl];rfl
        have hg:(zg M hM (some (z3 M 1 (by omega))))[2+(M-1-j)]? =some (zh M j 0 hj hrx,true):=by
          unfold zg;dsimp only;rw[Ec (o 1 _),B]
          simp only[List.getElem?_ofFn,show 2+(M-1-j)<M+2 by omega,↓reduceDIte,
           show 2+(M-1-j)≠0 by omega,show 2+(M-1-j)≠1 by omega,↓reduceIte,
           Nat.add_sub_cancel_left,Option.some.injEq,Prod.mk.injEq,and_true]
          exact fx (by dsimp only[zh];rw[Z])
        exact List.getElem?_eq_some_iff.mp (by simpa only[ji,Qj] using hg)
      · have Qj:zE M (zh M j 1 hj hrx,true)=2+(3*j+2):=by
         dsimp only[zE];rw[Eb (zm M j 1 hj hrx),zn,zl];rfl
        have ji:zP M (zh M j 1 hj hrx,true)=some (z3 M 0 (by omega)):=by
          dsimp only[zP];rw[Ed (zm M j 1 hj hrx),zl];rfl
        have hg:(zg M hM (some (z3 M 0 (by omega))))[2+(3*j+2)]? =some (zh M j 1 hj hrx,true):=by
          unfold zg;dsimp only;rw[Ec (o 0 _),B]
          simp only[List.getElem?_ofFn,show 2+(3*j+2)<3*M+2 by omega,↓reduceDIte,
           show 2+(3*j+2)≠0 by omega,show 2+(3*j+2)≠1 by omega,↓reduceIte,
           Nat.add_sub_cancel_left,zG,(I 2 (by omega)).1,
           (I 2 (by omega)).2]
        exact List.getElem?_eq_some_iff.mp (by simpa only[ji,Qj] using hg)
      · have Qj:zE M (zh M j 2 hj hrx,true)=2+(3*j+1):=by
         dsimp only[zE];rw[Eb (zm M j 2 hj hrx),zn,zl];rfl
        have ji:zP M (zh M j 2 hj hrx,true)=some (z3 M 0 (by omega)):=by
          dsimp only[zP];rw[Ed (zm M j 2 hj hrx),zl];rfl
        have hg:(zg M hM (some (z3 M 0 (by omega))))[2+(3*j+1)]? =some (zh M j 2 hj hrx,true):=by
          unfold zg;dsimp only;rw[Ec (o 0 _),B]
          simp only[List.getElem?_ofFn,show 2+(3*j+1)<3*M+2 by omega,↓reduceDIte,
           show 2+(3*j+1)≠0 by omega,show 2+(3*j+1)≠1 by omega,↓reduceIte,
           Nat.add_sub_cancel_left,zG,(I 1 (by omega)).1,
           (I 1 (by omega)).2]
        exact List.getElem?_eq_some_iff.mp (by simpa only[ji,Qj] using hg)
      · have Qj:zE M (zh M j 3 hj hrx,true)=2+3*j:=by
         dsimp only[zE];rw[Eb (zm M j 3 hj hrx),zn,zl];rfl
        have ji:zP M (zh M j 3 hj hrx,true)=some (z3 M 0 (by omega)):=by
          dsimp only[zP];rw[Ed (zm M j 3 hj hrx),zl];rfl
        have hg:(zg M hM (some (z3 M 0 (by omega))))[2+3*j]? =some (zh M j 3 hj hrx,true):=by
          unfold zg;dsimp only;rw[Ec (o 0 _),B]
          simp only[List.getElem?_ofFn,show 2+3*j<3*M+2 by omega,↓reduceDIte,
           show 2+3*j≠0 by omega,show 2+3*j≠1 by omega,↓reduceIte,
           Nat.add_sub_cancel_left,zG,U,S]
        exact List.getElem?_eq_some_iff.mp (by simpa only[ji,Qj] using hg)
      · exact(C ⟨rfl,rfl⟩).elim
      · omega
    · exact KB rx hrx b
       (by cases b with|false=>exact Em rfl|true=>exact El (fun h=>G ⟨by omega,rfl⟩))
       (by cases b with|false=>exact Em rfl|true=>exact El (fun h=>G ⟨by omega,rfl⟩))
       (by cases b with|false=>exact Em rfl|true=>exact El (fun h=>G ⟨by omega,rfl⟩))
       (by cases b with|false=>exact Em rfl|true=>exact El (fun h=>G ⟨by omega,rfl⟩))
       (by cases b with|false=>exact Em rfl|true=>exact El (fun h=>G ⟨by omega,rfl⟩))
   by_cases C:r=4∧b=true
   · rcases C with⟨C,rfl⟩
     have o:∀ q (hq:q<3),¬((z3 M q hq).1<9*M):=fun _ _=>by dsimp[z3];omega
     have B:∀ q (hq:q<3),(z3 M q hq).1-9*M=q:=fun _ _=>by dsimp[z3];omega
     have H:e%17=4:=C
     by_cases Qs:e/17=0
     · refine ZA (by simp[zE,zP,zg,jW,H,Qs,o,B]) ?_;simp[zE,zP,zg,jW,H,Qs,o,B,zh];omega
     · have RN:e/17-1+1<M:=by omega
       refine ZA (by simp[zE,zP,zg,jW,H,Qs,q5,qH]) ?_;simp[zE,zP,zg,jW,H,Qs,q5,qS,qH,qM,RN,zh];omega
   · have GI:(zh M j r hj hr,b)=((⟨e,he⟩,b):Fn (17*M+6)×Bool):=px (fx ff) rfl
     simpa only[GI] using jb r hr C
 · set s:=e-17*M;have hs:s<6:=by omega
   have Y:0<M:=hM;have yO:M-1<M:=by omega
   have KM:¬(M-1+1<M):=by omega
   have o:∀ q (hq:q<3),¬((z3 M q hq).1<9*M):=fun _ _=>by dsimp[z3];omega
   have B:∀ q (hq:q<3),(z3 M q hq).1-9*M=q:=fun _ _=>by dsimp[z3];omega
   have T:∀(k:ℕ) (hk:k<6),let dx:Fn (17*M+6)×Bool:=(zr M k hk,b)
    ∃ h,(zg M hM (zP M dx))[zE M dx]'h=dx:=by
    intro k hk;have YY:¬((zr M k hk).1<17*M):=by dsimp[zr];omega
    have Xa:(zr M k hk).1-17*M=k:=by dsimp[zr];omega
    have X:(zg M hM (zP M (zr M k hk,b)))[zE M (zr M k hk,b)]? =some (zr M k hk,b):=by
     rcases k with _|_|_|_|_|_|_<;>first|omega |(cases b<;>dsimp only[zE,zP]<;>
       rw[Ea YY,Ec YY,Xa]<;>dsimp only[zg]<;>
        first
       | rfl
       | simp only[Y,q5,qS,qH,o,B,qM,KM,
        ↓reduceDIte,↓reduceIte,List.getElem?_cons_zero,List.getElem?_cons_succ,
        List.getElem?_ofFn,show 0<3*M+2 by omega,show 1<3*M+2 by omega,
        show 0<M+2 by omega,show 1<M+2 by omega,Bo])
    exact List.getElem?_eq_some_iff.mp X
   have GI:(zr M s hs,b)=((⟨e,he⟩,b):Fn (17*M+6)×Bool):=px (fx (by dsimp[zr];omega)) rfl
   simpa only[GI] using T s hs
private lemma Rt (M : ℕ) (hM : 1 ≤ M) (o : Op (Fn (9 * M + 3))) :
 ∀(i:ℕ) (hi:i<(zg M hM o).length),zP M ((zg M hM o)[i]'hi)=o:=by
 have Zo:∀(a b c:Fn (17*M+6)×Bool),zP M a=o->zP M b=o->zP M c=o->
  ∀ s (hs:s<[a,b,c].length),zP M ([a,b,c][s]'hs)=o:=by
  intro a b c h1 h2 h3 s hs;rcases s with _|_|_|s;· exact h1
  · exact h2
  · exact h3
  · simp at hs;omega
 have Qx:∀(a b c d:Fn (17*M+6)×Bool),zP M a=o->zP M b=o->zP M c=o->zP M d=o->
  ∀ s (hs:s<[a,b,c,d].length),zP M ([a,b,c,d][s]'hs)=o:=by
  intro a b c d h1 h2 h3 h4 s hs;rcases s with _|_|_|_|s;· exact h1
  · exact h2
  · exact h3
  · exact h4
  · simp at hs;omega
 have q:∀ j (hj:j<M),zP M (qM M j hj)=some (qs M j 3 hj (by omega)):=by
   intro j hj;dsimp only[qM];split_ifs with h1
   · unfold zP;dsimp only;rw[Ed (zm M (j+1) 4 h1 (by omega))]
     simp only[zn,zl];rw[Ec (show j+1≠0 by omega)];rfl
   · have:j+1=M:=by omega
     have jW:¬((zr M 0 (by omega)).1<17*M):=by dsimp[zr];omega
     have U4:(zr M 0 (by omega)).1-17*M=0:=by dsimp[zr];omega
     unfold zP;dsimp only;rw[Ec jW,U4,Ed (show 0<M by omega)]
     exact cA some (fx (by dsimp only[qs];omega))
 rcases o with _|f
 · dsimp only[zg];apply Qx<;>simp[zP,zr]
 · dsimp only[zg];split_ifs with hf
   · let j:=f.1/9;have hj:j<M:=by omega
     rcases hq:f.1%9 with _|_|_|_|_|_|_|_|_|qx<;>first
      | omega |(first
      | (apply Zo<;>first
       | (exact(q j hj).trans (cA some (fx (by dsimp[qs];omega))))
       | (unfold zP;dsimp only;rw[Ed (zm M j _ hj _)];
          simp only[zn,zl,Option.some.injEq];exact fx (by dsimp[qs];omega)))
      | (apply Qx<;>first
       | (exact(q j hj).trans (cA some (fx (by dsimp[qs];omega))))
       | (unfold zP;dsimp only;rw[Ed (zm M j _ hj _)];
          simp only[zn,zl,Option.some.injEq];exact fx (by dsimp[qs];omega))))
   · have l:f.1-9*M=0∨f.1-9*M=1∨f.1-9*M=2:=by have:=f.2;omega
     rcases l with h|h|h<;>rw[h]
     · intro i hi;simp only[B4] at hi;simp only[B1]
       split_ifs with h0 h1
       · simp[zP,zr,z3,Fin.ext_iff];omega
       · simp[zP,zr,z3,Fin.ext_iff];omega
       · rw[(qG M (i-2) (by omega)).2.2.1];simp[z3,Fin.ext_iff];omega
     · intro i hi;simp only[B4] at hi;simp only[B1]
       split_ifs with h0 h1
       · simp[zP,zr,z3,Fin.ext_iff];omega
       · simp[zP,zr,z3,Fin.ext_iff];omega
       · unfold zP;dsimp only;rw[Ed (zm M _ 0 (by omega) (by omega))]
         simp only[zl];exact cA some (fx (by dsimp[z3];omega))
     · apply Qx<;>first
        | (simp[zP,zr,z3,Fin.ext_iff];omega)
        | (unfold zP;dsimp only;rw[Ed (zm M 0 4 hM (by omega))];
           simp only[zn,zl,↓reduceDIte];exact cA some (fx (by dsimp[z3];omega)))
private lemma ZY (M : ℕ) (j q : ℕ) (hj : j < M) (hq : q < 9)
 (YB : zi M (qM M j hj) = zR M (j + 1) (by omega) ∧
   zi M (dartRev (17 * M + 6) (qM M j hj)) = zC M (3 * j + 3) (by omega)) :
 let l:Ls (Fn (17*M+6)×Bool):=let c:=fun(r:ℕ) (hr:r<17)=>zh M j r hj hr
   match q with
   | 0=>[(c 0 (by omega),false),(c 6 (by omega),false),(c 5 (by omega),false)]
   | 1=>[(c 1 (by omega),false),(c 8 (by omega),false),(c 7 (by omega),false)]
   | 2=>[(c 3 (by omega),false),(c 10 (by omega),false),(c 9 (by omega),false)]
   | 3=>[qM M j hj,(c 7 (by omega),true),(c 11 (by omega),true),
      (c 6 (by omega),true)]
   | 4=>[(c 2 (by omega),false),(c 9 (by omega),true),(c 12 (by omega),true),
      (c 8 (by omega),true)]
   | 5=>[(c 4 (by omega),false),(c 5 (by omega),true),(c 13 (by omega),true),
      (c 10 (by omega),true)]
   | 6=>[(c 14 (by omega),false),(c 11 (by omega),false),(c 15 (by omega),true)]
   | 7=>[(c 15 (by omega),false),(c 12 (by omega),false),(c 16 (by omega),true)]
   | _=>[(c 16 (by omega),false),(c 13 (by omega),false),(c 14 (by omega),true)]
 ∀ s (hs:s<l.length),zi M (dartRev (17*M+6) (l[s]'hs))=
    zi M (l[(s+1)%l.length]'(An _ (Ei (A2 _) hs))):=by
 have Zo:∀ a b c:Fn (17*M+6)×Bool,zi M (dartRev _ a)=zi M b->zi M (dartRev _ b)=zi M c->
  zi M (dartRev _ c)=zi M a->
  ∀ s (hs:s<[a,b,c].length),zi M (dartRev _ ([a,b,c][s]'hs))=
    zi M ([a,b,c][(s+1)% [a,b,c].length]'(An _ (by simp))):=by
  intro a b c h1 h2 h3 s hs;rcases s with _|_|_|s
  · exact h1
  · exact h2
  · simpa using h3
  · simp at hs;omega
 have Qx:∀ a b c d:Fn (17*M+6)×Bool,zi M (dartRev _ a)=zi M b->zi M (dartRev _ b)=zi M c->
  zi M (dartRev _ c)=zi M d->zi M (dartRev _ d)=zi M a->
  ∀ s (hs:s<[a,b,c,d].length),zi M (dartRev _ ([a,b,c,d][s]'hs))=
    zi M ([a,b,c,d][(s+1)% [a,b,c,d].length]'(An _ (by simp))):=by
  intro a b c d h1 h2 h3 h4 s hs;rcases s with _|_|_|_|s
  · exact h1
  · exact h2
  · exact h3
  · simpa using h4
  · simp at hs;omega
 have o:∀(r:ℕ) (hr:r<17) (b:Bool),zi M (zh M j r hj hr,b)=let p:=match r with
    | 0=>(zR M j (by omega),zR M (j+1) (by omega))
    | 1=>(zC M (3*j+3) (by omega),zC M (3*j+2) (by omega))
    | 2=>(zC M (3*j+2) (by omega),zC M (3*j+1) (by omega))
    | 3=>(zC M (3*j+1) (by omega),zC M (3*j) (by omega))
    | 4=>(zC M (3*j) (by omega),zR M j (by omega))| 5=>(zA M j 0 hj (by omega),zR M j (by omega))
    | 6=>(zR M (j+1) (by omega),zA M j 0 hj (by omega))
    | 7=>(zA M j 1 hj (by omega),zC M (3*j+3) (by omega))
    | 8=>(zC M (3*j+2) (by omega),zA M j 1 hj (by omega))
    | 9=>(zA M j 2 hj (by omega),zC M (3*j+1) (by omega))
    | 10=>(zC M (3*j) (by omega),zA M j 2 hj (by omega))
    | 11=>(zA M j 0 hj (by omega),zA M j 1 hj (by omega))
    | 12=>(zA M j 1 hj (by omega),zA M j 2 hj (by omega))
    | 13=>(zA M j 2 hj (by omega),zA M j 0 hj (by omega))| 14=>(jh M j hj,zA M j 0 hj (by omega))
    | 15=>(jh M j hj,zA M j 1 hj (by omega))| _=>(jh M j hj,zA M j 2 hj (by omega))
   if b=true then p.2 else p.1:=by
  intro r hr b;dsimp only[zi,zu];rw[Ed (zm M j r hj hr)]
  simp only[zn,zl];rcases r with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_<;>first|omega|(cases b<;>rfl)
 have QZ:∀ e b,dartRev (17*M+6) (e,b)=(e,!b):=fun _ _=>rfl
 intro l;rcases q with _|_|_|_|_|_|_|_|_|_<;>first
  | omega
  | (apply Zo<;>(rw[QZ,o,o];rfl))
  | (apply Qx<;>first
   | (rw[YB.2,o];rfl)
   | (rw[YB.1,QZ,o];rfl)
   | (rw[QZ,o,o];rfl))
private lemma KG (M : ℕ) (hM : 1 ≤ M) (z9 : ∀ o : Op (Fn (9 * M + 3)), 0 < (zg M hM o).length)
 (o : Op (Fn (9 * M + 3))) :∀(i:ℕ) (hi:i< (zg M hM o).length),
 zi M (dartRev (17*M+6) ((zg M hM o)[i]'hi))=
  zi M ((zg M hM o)[(i+1)%(zg M hM o).length]'(An _ (z9 o))):=by
 have YB:∀ j (hj:j<M),zi M (qM M j hj)=zR M (j+1) (by omega)∧
  zi M (dartRev (17*M+6) (qM M j hj))=zC M (3*j+3) (by omega):=by
  intro j hj;dsimp only[qM];split_ifs with h1
  · refine⟨?_,?_⟩
    · dsimp[zi,zu];simp only[zm,zn,zl,↓reduceDIte]
    · dsimp[zi,dartRev,zu];simp only[zm,zn,zl,↓reduceDIte];exact fx (by dsimp[zC];omega)
  · have:j+1=M:=by omega
    refine⟨?_,?_⟩<;>(simp[zi,dartRev,zu,zr,zR,zC,Fin.ext_iff];omega)
 rcases o with _|f
 · intro i hi;rcases i with _|_|_|_|i<;>first|(simp[zg] at hi;omega) |simp[zg,zi,dartRev,zu,zr]
 · dsimp only[zg];split_ifs with hf
   · exact fun i hi=>ZY M (f.1/9) (f.1%9) (by omega) (by omega) (YB _ (by omega)) i hi
   · have l:∀ r (hr:r<6) (b:Bool),zi M (zr M r hr,b)=let p:=match r with
        | 0=>(zR M M (Ej M),zC M (3*M) (Ej _))| 1=>(jG M,zC M 0 (A2 _))| 2=>(zC M (3*M) (Ej _),jG M)
        | 3=>(zR M 0 (A2 _),jP M)| 4=>(jP M,zR M M (Ej M))| _=>(jG M,jP M)
       if b=true then p.2 else p.1:=by
      intro r hr b;dsimp only[zi,zu];rw[Ec (show ¬(zr M r hr).1<17*M by dsimp[zr];omega)]
      simp only[show(zr M r hr).1-17*M=r by dsimp only[zr];exact Nat.add_sub_cancel_left _ _]
      rcases r with _|_|_|_|_|_<;>cases b<;>rfl
     have B:∀ j (hj:j<M) (b:Bool),zi M (zh M j 0 hj (by omega),b)=
        if b=true then zR M (j+1) (by omega) else zR M j (by omega):=by
      intro j hj b;dsimp only[zi,zu];rw[Ed (zm M j 0 hj (by omega))];simp only[zn,zl]
     have QZ:∀ e b,dartRev (17*M+6) (e,b)=(e,!b):=fun _ _=>rfl
     have C:∀{n:ℕ} (hn:0<n) (g:Fn n->Fn (17*M+6)×Bool),
      (∀ i (hi:i<n),zi M (dartRev (17*M+6) (g ⟨i,hi⟩))=zi M (g ⟨(i+1)%n,An _ hn⟩))->
      ∀ i (hi:i<(List.ofFn g).length),zi M (dartRev (17*M+6) ((List.ofFn g)[i]'hi))=
        zi M ((List.ofFn g)[(i+1)%(List.ofFn g).length]'(An _ (by rw[B4];exact hn))):=by
      intro n hn g H i hi;rw[B4] at hi;simp only[B4,B1];exact H i hi
     have G:∀ s:ℕ,s<3->let lb:Ls (Fn (17*M+6)×Bool):=match s with
       | 0=>List.ofFn (fun i:Fn (3*M+2)=>
        if i.1=0 then(zr M 2 (by omega),false)
        else if i.1=1 then(zr M 1 (by omega),false)
        else zG M (i.1-2) (by omega))
       | 1=>List.ofFn (fun i:Fn (M+2)=>
        if i.1=0 then(zr M 3 (by omega),false)
        else if i.1=1 then(zr M 4 (by omega),false)
        else(zh M (M-1-(i.1-2)) 0 (by omega) (by omega),true))
       | _=>[(zr M 1 (by omega),true),(zr M 5 (by omega),false),
          (zr M 3 (by omega),true),(zh M 0 4 (by omega) (by omega),true)]
      ∀ i (hi:i<lb.length),zi M (dartRev (17*M+6) (lb[i]'hi))=
        zi M (lb[(i+1)%lb.length]'(An _ (Ei (A2 _) hi))):=by
      intro s fR lb;rcases s with _|_|_|s
      · refine C (by omega) _ (fun i hi=> ?_);dsimp only
        by_cases h0:i=0
        · subst h0;have yO:(0+1)%(3*M+2)=1:=Ao (by omega);rw[Eb rfl,Ea (by omega),Eb yO,QZ,l,l];rfl
        · by_cases h1:i=1
          · subst h1;have VC:(1+1)%(3*M+2)=2:=Ao (by omega)
            rw[Ea h0,Eb rfl,Ea (by omega),Ea (by omega),QZ,l]
            simp only[VC,Nat.sub_self];exact(qG M 0 (by omega)).1.symm
          · rw[Ea h0,Ea h1,(qG M (i-2) (by omega)).2.1]
            by_cases hl:i+1=3*M+2
            · have Wv:(i+1)%(3*M+2)=0:=by rw[hl,A3]
              rw[Eb Wv,l];exact fx (by simp[zC];omega)
            · have q:(i+1)%(3*M+2)=i+1:=Ao (by omega)
              rw[Ea (by omega),Ea (by omega),(qG M ((i+1)%(3*M+2)-2) (by rw[q];omega)).1]
              exact fx (by dsimp[zC];omega)
      · refine C (by omega) _ (fun i hi=> ?_);dsimp only
        by_cases h0:i=0
        · subst h0;have yO:(0+1)%(M+2)=1:=Ao (by omega);rw[Eb rfl,Ea (by omega),Eb yO,QZ,l,l];rfl
        · by_cases h1:i=1
          · subst h1;have VC:(1+1)%(M+2)=2:=Ao (by omega)
            rw[Ea h0,Eb rfl,Ea (by omega),Ea (by omega),QZ,l,B];dsimp only
            exact fx (by simp only[VC];dsimp[zR];omega)
          · rw[Ea h0,Ea h1,QZ,A8,B]
            by_cases hl:i+1=M+2
            · have Wv:(i+1)%(M+2)=0:=by rw[hl,A3]
              rw[Eb Wv,l];exact fx (by simp[zR];omega)
            · have q:(i+1)%(M+2)=i+1:=Ao (by omega);simp only[Bool.false_eq_true,↓reduceIte]
              rw[Ea (by rw[q];omega),Ea (by rw[q];omega),B]
              exact fx (by simp[q,zR];omega)
      · have Xw:lb=[(zr M 1 (by omega),true),(zr M 5 (by omega),false),
         (zr M 3 (by omega),true),(zh M 0 4 hM (by omega),true)]:=rfl
        intro i hi;rw[Xw] at hi;simp only[Xw,B2,B3];rcases i with _|_|_|_|i
        · rw[Az];change _=zi M (zr M 5 _,false);rw[QZ,l,l];rfl
        · change zi M (dartRev _ (zr M 5 _,false))=zi M (zr M 3 _,true);rw[QZ,l,l];rfl
        · change zi M (dartRev _ (zr M 3 _,true))=zi M (zh M 0 4 hM _,true)
          rw[QZ,l];dsimp only[zi,zu];rw[Ed (zm M 0 4 hM (by omega))];simp only[zn,zl];rfl
        · change zi M (dartRev _ (zh M 0 4 hM _,true))=zi M (zr M 1 _,true)
          rw[QZ,l];dsimp only[zi,zu];rw[Ed (zm M 0 4 hM (by omega))];simp only[zn,zl];rfl
        · simp only[B2,B3] at hi;omega
      · omega
     exact fun i hi=>G (f.1-9*M) (by have:=f.2;omega) i hi
private lemma GZ (M : ℕ) (hM : 1 ≤ M) (u v : Fn (8 * M + 4)) : Am (fun a b=>∃ d,zi M d=a∧
  zi M (dartRev (17*M+6) d)=b) u v:=by
 let r:Fn (8*M+4)->Fn (8*M+4)->Prop:=fun a b=>
  ∃ d:Fn (17*M+6)×Bool,zi M d=a∧zi M (dartRev (17*M+6) d)=b
 have B:∀ a b,r a b->r b a:=fun _ _ ⟨d,ha,hb⟩=>⟨dartRev _ d,hb,by rwa[zT]⟩
 have q:∀ k (hk:k≤3*M),Am r (zC M 0 (A2 _)) (zC M k hk):=by
  intro k;induction k with
  | zero=>intro _;exact D5
  | succ k ih=>
   intro hk;refine D4 (ih (by omega)) ⟨zG M k (by omega),?_,?_⟩
   · exact(qG M k (by omega)).1
   · exact(qG M k (by omega)).2.1
 have o:∀ j (hj:j≤M),Am r (zC M 0 (A2 _)) (zR M j hj):=by
  intro j;induction j with
  | zero=>
   intro _
   exact D6 ⟨(zh M 0 4 hM (by omega),false),by simp[zi,zu,zm,zn,zl],by simp[zi,dartRev,zu,zm,zn,zl]⟩
  | succ j ih=>
   intro hj;have RN:j<M:=by omega
   exact D4 (ih (by omega)) ⟨(zh M j 0 RN (by omega),false),by simp[zi,zu,zm,zn,zl],
     by simp[zi,dartRev,zu,zm,zn,zl]⟩
 have UH:∀ x:Fn (8*M+4),Am r (zC M 0 (A2 _)) x:=by
  intro x
  by_cases hT:x.1≤3*M
  · exact q x.1 hT
  · by_cases hB:x.1≤4*M+1
    · convert o (x.1-(3*M+1)) (by omega) using 1
      apply fx;simp[zR];omega
    · by_cases hP:x.1=4*M+2
      · have hx:x=jG M:=fx hP
        rw[hx];exact D6 ⟨(zr M 1 (by omega),true),by simp[zi,zu,zr],by simp[zi,dartRev,zu,zr]⟩
      · by_cases hQ:x.1=4*M+3
        · have hx:x=jP M:=fx hQ
          rw[hx];exact D4 (o 0 (A2 _))
           ⟨(zr M 3 (by omega),false),by simp[zi,zu,zr],by simp[zi,dartRev,zu,zr]⟩
        · set j:=(x.1-(4*M+4))/4;have hj:j<M:=by have:=x.2;omega
          set a:=(x.1-(4*M+4))%4;have ha:a<4:=by omega
          have l:Am r (zC M 0 (A2 _))
           (zA M j 0 hj (by omega)):=
           D4 (o j (by omega))
             ⟨(zh M j 5 hj (by omega),true),by simp[zi,zu,zm,zn,zl],by simp[zi,dartRev,zu,zm,zn,zl]⟩
          have Uv:x.1=4*M+4+4*j+a:=by have hd:4*j+a=x.1-(4*M+4):=Bz (x.1-(4*M+4)) 4;omega
          rcases a with _|_|_|_|a
          · have Gv:x=zA M j 0 hj (by omega):=fx (by dsimp[zA];omega)
            simpa only[Gv] using l
          · exact D4 l ⟨(zh M j 11 hj (by omega),false),by simp[zi,zu,zm,zn,zl],
             by simp[zi,dartRev,zu,zm,zn,zl,zA,Fin.ext_iff];omega⟩
          · exact D4 l ⟨(zh M j 13 hj (by omega),true),by simp[zi,zu,zm,zn,zl],
             by simp[zi,dartRev,zu,zm,zn,zl,zA,Fin.ext_iff];omega⟩
          · exact D4 l ⟨(zh M j 14 hj (by omega),true),by simp[zi,zu,zm,zn,zl],
             by simp[zi,dartRev,zu,zm,zn,zl,jh,Fin.ext_iff];omega⟩
          · omega
 exact D7 (yr B (UH u)) (UH v)
private lemma GK (M : ℕ) (hM : 1 ≤ M) (v : Fn (8 * M + 4)) :
 ∀(i:ℕ) (hi:i<(zp M hM v).length),zi M ((zp M hM v)[i]'hi)=v:=by
 have Ql:∀ r (hr:r<6),¬((zr M r hr).1<17*M)∧(zr M r hr).1-17*M=r:=
  fun _ _=>⟨by dsimp[zr];omega,by dsimp[zr];omega⟩
 have jX:∀(l:Ls (Fn (17*M+6)×Bool)),(∀ d∈l,(zi M d).1=v.1)->∀ s (hs:s<l.length),zi M (l[s]'hs)=v:=
  fun _ H _ hs=>fx (H _ (List.getElem_mem hs))
 have Gn:∀ j r (hj:j<M) (hr:r<17) (b:Bool),(zi M (zh M j r hj hr,b)).1=v.1↔
   (if b=true then(zu M (zh M j r hj hr)).2 else(zu M (zh M j r hj hr)).1).1=v.1:=
  fun _ _ _ _ _=>Iff.rfl
 clear Gn;have yO:M-1<M:=by omega
 dsimp only[zp]
 split_ifs with hT Ve U5 hB Qs Ko hP hQ
 · apply jX;rintro _ h;simp only[C1,C2,or_false] at h
   rcases h with rfl|rfl|rfl|rfl<;>(dsimp only[zi,zu];first
    | (simp only[zm,zn,zl,Bool.false_eq_true,↓reduceDIte,↓reduceIte,zC];omega)
    | (rw[Ec (Ql _ _).1];simp only[(Ql _ _).2];dsimp[zC];omega))
 · apply jX;rintro _ h;simp only[C1,C2,or_false] at h
   rcases h with rfl|rfl|rfl|rfl<;>(dsimp only[zi,zu];first
    | (simp only[zm,zn,zl,Bool.false_eq_true,↓reduceDIte,↓reduceIte,zC];omega)
    | (rw[Ec (Ql _ _).1];simp only[(Ql _ _).2];dsimp[zC];omega))
 · have hj:v.1/3<M:=by omega
   have Qc:v.1/3-1<M:=by omega
   rcases S5:v.1%3 with _|_|_|_
   · apply jX;rintro _ h;simp only[C1,C2,or_false] at h
     rcases h with rfl|rfl|rfl|rfl|rfl<;>
      (dsimp only[zi,zu];
       simp only[zm,zn,zl,Bool.false_eq_true,↓reduceDIte,↓reduceIte,zC];omega)
   · apply jX;rintro _ h;simp only[C1,C2,or_false] at h
     rcases h with rfl|rfl|rfl<;>
      (dsimp only[zi,zu];
       simp only[zm,zn,zl,Bool.false_eq_true,↓reduceDIte,↓reduceIte,zC];omega)
   · apply jX;rintro _ h;simp only[C1,C2,or_false] at h
     rcases h with rfl|rfl|rfl<;>
      (dsimp only[zi,zu];
       simp only[zm,zn,zl,Bool.false_eq_true,↓reduceDIte,↓reduceIte,zC];omega)
   · omega
 · apply jX;rintro _ h;simp only[C1,C2,or_false] at h
   rcases h with rfl|rfl|rfl|rfl<;>(dsimp only[zi,zu];first
    | (simp only[zm,zn,zl,Bool.false_eq_true,↓reduceDIte,↓reduceIte,zR];omega)
    | (rw[Ec (Ql _ _).1];simp only[(Ql _ _).2];dsimp[zR];omega))
 · apply jX;rintro _ h;simp only[C1,C2,or_false] at h
   rcases h with rfl|rfl|rfl|rfl<;>(dsimp only[zi,zu];first
    | (simp only[zm,zn,zl,Bool.false_eq_true,↓reduceDIte,↓reduceIte,zR];omega)
    | (rw[Ec (Ql _ _).1];simp only[(Ql _ _).2];dsimp[zR];omega))
 · have hj:v.1-(3*M+1)<M:=by omega
   have Qc:v.1-(3*M+1)-1<M:=by omega
   apply jX;rintro _ h;simp only[C1,C2,or_false] at h
   rcases h with rfl|rfl|rfl|rfl|rfl<;>
    (dsimp only[zi,zu];
     simp only[zm,zn,zl,Bool.false_eq_true,↓reduceDIte,↓reduceIte,zR];omega)
 · apply jX;rintro _ h;simp only[C1,C2,or_false] at h
   rcases h with rfl|rfl|rfl<;>(simp[zi,zu,zr,jG];omega)
 · apply jX;rintro _ h;simp only[C1,C2,or_false] at h
   rcases h with rfl|rfl|rfl<;>(simp[zi,zu,zr,jP];omega)
 · have hj:(v.1-(4*M+4))/4<M:=by have:=v.2;omega
   rcases gt:(v.1-(4*M+4))%4 with _|_|_|_|_
   · apply jX;rintro _ h;simp only[C1,C2,or_false] at h
     rcases h with rfl|rfl|rfl|rfl|rfl<;>
      (dsimp only[zi,zu];
       simp only[zm,zn,zl,Bool.false_eq_true,↓reduceDIte,↓reduceIte,zA];omega)
   · apply jX;rintro _ h;simp only[C1,C2,or_false] at h
     rcases h with rfl|rfl|rfl|rfl|rfl<;>
      (dsimp only[zi,zu];
       simp only[zm,zn,zl,Bool.false_eq_true,↓reduceDIte,↓reduceIte,zA];omega)
   · apply jX;rintro _ h;simp only[C1,C2,or_false] at h
     rcases h with rfl|rfl|rfl|rfl|rfl<;>
      (dsimp only[zi,zu];
       simp only[zm,zn,zl,Bool.false_eq_true,↓reduceDIte,↓reduceIte,zA];omega)
   · apply jX;rintro _ h;simp only[C1,C2,or_false] at h
     rcases h with rfl|rfl|rfl<;>
      (dsimp only[zi,zu];
       simp only[zm,zn,zl,Bool.false_eq_true,↓reduceDIte,↓reduceIte,jh];omega)
   · omega
private lemma Uu (M : ℕ) (hM : 1 ≤ M) (v : Fn (8 * M + 4)) : (zp M hM v).Nodup:=by
 have jo:∀(a b:Fn (17*M+6)×Bool),a.1.1≠b.1.1->a≠b:=fun _ _ h he=>h (cA (fun x=>x.1.1) he)
 have h3:∀ a b c:Fn (17*M+6)×Bool,a.1.1≠b.1.1->a.1.1≠c.1.1->b.1.1≠c.1.1->[a,b,c].Nodup:=by
  intro a b c h1 h2 h3;simp[jo a b h1,jo a c h2,jo b c h3]
 have h4:∀ a b c d:Fn (17*M+6)×Bool,a.1.1≠b.1.1->a.1.1≠c.1.1->a.1.1≠d.1.1->
  b.1.1≠c.1.1->b.1.1≠d.1.1->c.1.1≠d.1.1->[a,b,c,d].Nodup:=by
  intro a b c d h1 h2 h3 h4 h5 h6;simp[jo a b h1,jo a c h2,jo a d h3,jo b c h4,jo b d h5,jo c d h6]
 have h5:∀ a b c d e:Fn (17*M+6)×Bool,a.1.1≠b.1.1->a.1.1≠c.1.1->a.1.1≠d.1.1->a.1.1≠e.1.1->
  b.1.1≠c.1.1->b.1.1≠d.1.1->b.1.1≠e.1.1->
  c.1.1≠d.1.1->c.1.1≠e.1.1->d.1.1≠e.1.1->[a,b,c,d,e].Nodup:=by
  intro a b c d e h1 h2 h3 h4 h5 h6 h7 h8 h9 h0
  simp[jo a b h1,jo a c h2,jo a d h3,jo a e h4,jo b c h5,
   jo b d h6,jo b e h7,jo c d h8,jo c e h9,jo d e h0]
 dsimp only[zp]
 split_ifs with hT Ve U5 hB Qs Ko hP hQ
 · apply h4<;>(dsimp[zh,zr];omega)
 · apply h4<;>(dsimp[zh,zr];omega)
 · rcases v.1%3 with _|_|_<;>first
    | (apply h5<;>(dsimp[zh,zr];omega))
    | (apply h3<;>(dsimp[zh,zr];omega))
 · apply h4<;>(dsimp[zh,zr];omega)
 · apply h4<;>(dsimp[zh,zr];omega)
 · apply h5<;>(dsimp[zh,zr];omega)
 · apply h3<;>(dsimp[zh,zr];omega)
 · apply h3<;>(dsimp[zh,zr];omega)
 · rcases(v.1-(4*M+4))%4 with _|_|_|_<;>first
    | (apply h5<;>(dsimp[zh,zr];omega))
    | (apply h3<;>(dsimp[zh,zr];omega))
private abbrev jS (M : ℕ) (hM : 1 ≤ M) :zc:=
 have z9:∀ o:Op (Fn (9*M+3)),0<(zg M hM o).length:=by
  rintro(_|f)
  · simp[zg]
  · dsimp only[zg];split_ifs with hf
    · set q:=f.1%9;have:q<9:=by omega
      rcases q with _|_|_|_|_|_|_|_|_|q<;>first|omega|simp
    · set s:=f.1-9*M;have:s<3:=by omega
      rcases s with _|_|_|s<;>first|omega|simp
 have jM:∀ v:Fn (8*M+4),3≤(zp M hM v).length:=by
  intro v;dsimp only[zp]
  split_ifs with hT Ve U5 hB Qs Ko hP hQ
  · simp
  · simp
  · set r:=v.1%3;have:r<3:=by omega
    rcases r with _|_|_|r<;>first|omega|simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · set a:=(v.1-(4*M+4))%4;have:a<4:=by omega
    rcases a with _|_|_|_|a<;>first|omega|simp
 have l:=Wh M hM;have B:=Vb M hM z9 jM
 {
  V:=8*M+4
  E:=17*M+6,F:=9*M+3
  faces_pos:=by omega
  euler:=by omega
  src:=zi M,lf:=zP M,qF0:=zg M hM,qP0:=zE M,hfpos:=fun d=>(Zq M hM d).1,hfget:=fun d=>(Zq M hM d).2
  hftag:=Rt M hM,qfd:=fun o=>List.Nodup.of_map (zi M) (yv M hM o),qfn:=z9,qfc:=KG M hM z9
  qV0:=zp M hM,qQ0:=jY M,hvpos:=fun d=>(l d).1,hvget:=fun d=>(l d).2,hvtag:=GK M hM,qvd:=Uu M hM
  qvn:=fun v=>Bt (by omega) (jM v),qvr:=B
  conn:=GZ M hM}
private abbrev sLd (M : ℕ) (hM : 1 ≤ M) :Ah:= zc.qtd (jS M hM)
private lemma yG (M : ℕ) (hM : 1 ≤ M) (k : ℕ) (hk : k < 3 * M) :
 (sLd M hM).Adj (zC M k (by omega)) (zC M (k+1) (by omega)):=
 ⟨zG M k hk,(qG M k hk).1,(qG M k hk).2.1⟩
private lemma WE (M : ℕ) (hM : 1 ≤ M) (j : ℕ) (hj : j < M) :
 (sLd M hM).Adj (zR M j (by omega)) (zR M (j+1) (by omega)):=by
 refine⟨(zh M j 0 hj (by omega),false),?_,?_⟩<;>simp[sLd,zc.qtd,jS,PlanarDiskComplex.dst,dartRev,
    zi,zu,zm,zn,zl]
private lemma qX (M : ℕ) (hM : 1 ≤ M) (j : ℕ) (hj : j ≤ M) :
 (sLd M hM).Adj (zC M (3*j) (by omega)) (zR M j hj):=by
 by_cases jW:j<M
 · refine⟨(zh M j 4 jW (by omega),false),?_,?_⟩<;>simp[sLd,zc.qtd,jS,PlanarDiskComplex.dst,dartRev,
     zi,zu,zh,show 17*j+4<17*M by omega,show(17*j+4)/17=j by omega,
     show(17*j+4)%17=4 by omega]
 · have VD:j=M:=by omega
   refine⟨(zr M 0 (by omega),true),?_,?_⟩
   · simp[sLd,zc.qtd,jS,zi,zu,zr,zC,VD]
   · simp[sLd,zc.qtd,jS,PlanarDiskComplex.dst,dartRev,zi,zu,zr,zR,VD]
private lemma q7 (M : ℕ) (hM : 1 ≤ M) (j : ℕ) (hj : j < M) :
 let K:=sLd M hM;let o0:=zA M j 0 hj (by omega);let o1:=zA M j 1 hj (by omega)
 let o2:=zA M j 2 hj (by omega)
 K.Adj o0 o1∧K.Adj o1 o2∧K.Adj o2 o0∧
 K.Adj (jh M j hj) o0∧K.Adj (jh M j hj) o1∧K.Adj (jh M j hj) o2∧
 K.Adj (zR M j (by omega)) o0∧K.Adj (zR M (j+1) (by omega)) o0∧
 K.Adj (zC M (3*j+3) (by omega)) o1∧K.Adj (zC M (3*j+2) (by omega)) o1∧
 K.Adj (zC M (3*j+1) (by omega)) o2∧K.Adj (zC M (3*j) (by omega)) o2:=by
 have Jz:∀ r<17,(17*j+r<17*M)∧(17*j+r)/17=j∧(17*j+r)%17=r:=fun r hr=>⟨by omega,by omega,by omega⟩
 have ZA:∀(r:ℕ) (hr:r<17) (b:Bool),(sLd M hM).Adj (zi M (zh M j r hj hr,b))
   (zi M (zh M j r hj hr,!b)):=fun r hr b=>⟨(zh M j r hj hr,b),rfl,rfl⟩
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 · simpa[zi,zu,zh,Jz 11 (by omega)] using ZA 11 (by omega) false
 · simpa[zi,zu,zh,Jz 12 (by omega)] using ZA 12 (by omega) false
 · simpa[zi,zu,zh,Jz 13 (by omega)] using ZA 13 (by omega) false
 · simpa[zi,zu,zh,Jz 14 (by omega)] using ZA 14 (by omega) false
 · simpa[zi,zu,zh,Jz 15 (by omega)] using ZA 15 (by omega) false
 · simpa[zi,zu,zh,Jz 16 (by omega)] using ZA 16 (by omega) false
 · simpa[zi,zu,zh,Jz 5 (by omega)] using ZA 5 (by omega) true
 · simpa[zi,zu,zh,Jz 6 (by omega)] using ZA 6 (by omega) false
 · simpa[zi,zu,zh,Jz 7 (by omega)] using ZA 7 (by omega) true
 · simpa[zi,zu,zh,Jz 8 (by omega)] using ZA 8 (by omega) false
 · simpa[zi,zu,zh,Jz 9 (by omega)] using ZA 9 (by omega) true
 · simpa[zi,zu,zh,Jz 10 (by omega)] using ZA 10 (by omega) false
private lemma yo (M : ℕ) (hM : 1 ≤ M) : (sLd M hM).IsVertexThreeConnected:=by
 let K:=sLd M hM;let R:Fn (8*M+4)->Prop:=fun v=>4*M+4≤v.1∧(v.1-(4*M+4))%4<3
 have l:∀ j a (hj:j<M) (ha:a<3),R (zA M j a hj ha):=
  fun j a hj ha=>⟨by simp[zA];omega,by simp[zA];omega⟩
 have VM:∀(r:ℕ) (hr:r<6) {a b},(zu M (zr M r hr)).1=a->
  (zu M (zr M r hr)).2=b->K.Adj a b:=fun r hr {_ _} ha hb=>⟨(zr M r hr,false),ha,hb⟩
 have Rm:K.Adj (jG M) (zC M 0 (A2 _)):=VM 1 (by omega) (by simp[zu,zr]) (by simp[zu,zr])
 have bU:K.Adj (zC M (3*M) (Ej _)) (jG M):=VM 2 (by omega) (by simp[zu,zr]) (by simp[zu,zr])
 have KO:K.Adj (zR M 0 (A2 _)) (jP M):=VM 3 (by omega) (by simp[zu,zr]) (by simp[zu,zr])
 have GP:K.Adj (jP M) (zR M M (Ej M)):=VM 4 (by omega) (by simp[zu,zr]) (by simp[zu,zr])
 have gR:K.Adj (jG M) (jP M):=VM 5 (by omega) (by simp[zu,zr]) (by simp[zu,zr])
 have I:∀{p q:Ls (Fn (8*M+4))} {x y:Fn (8*M+4)},
    zx K p->zx K q->p.getLast? =some x->q.head? =some y->K.Adj x y->
    zx K (p++q):=by
   intro p q x y hp hq hl hh hxy
   induction p with
   | nil=>cases hl
   | cons a as ih=>
    cases as with
    | nil=>
     cases Au hl
     cases q with
     | nil=>cases hh
     | cons b bs=>cases Au hh;exact⟨hxy,hq⟩
    | cons c cs=>exact⟨hp.1,ih hp.2 hl⟩
 have Za:∀(lo d:ℕ) (KK:lo+d≤3*M),let L:=List.ofFn (fun t:Fn (d+1)=>zC M (lo+t.1) (by omega))
    L.head? =some (zC M lo (by omega))∧
    L.getLast? =some (zC M (lo+d) KK)∧
    zx K L∧
    (∀ x∈L,lo≤x.1∧x.1≤lo+d):=by
   intro lo d;induction d with
   | zero=>intro KK;simp[zx,zC]
   | succ d ih=>
    intro KK;obtain⟨hh,hl,hc,hm⟩:=ih (by omega)
    set L0:=List.ofFn (fun t:Fn (d+1)=>zC M (lo+t.1) (by omega))
    have qr:List.ofFn (fun t:Fn (d+2)=>zC M (lo+t.1) (by omega))=L0++[zC M (lo+d+1) (by omega)]:=by
      apply List.ext_getElem (by simp[L0])
      intro i Vy WI;simp only[B4] at Vy;rw[B1]
      by_cases R8:i<d+1
      · rw[A4 (by simp[L0,R8])];dsimp only[L0];rw[B1]
      · have VO:i=d+1:=by omega
        rw[A5 (by simp[L0];omega)]
        simp[L0,VO,zC,Fin.ext_iff];omega
    rw[qr]
    refine⟨by cases hL:L0 with|nil=>simp[hL] at hh | cons _ _=>simpa[hL] using hh,
      by simp[Nat.add_assoc],I hc trivial hl rfl (yG M hM (lo+d) (by omega)),?_⟩
    intro x hx;rcases List.mem_append.mp hx with K0|hx1
    · have:=hm x K0;omega
    · simp only[List.mem_singleton] at hx1;rw[hx1];simp[zC];omega
 have Zj:∀{p:Ls (Fn (8*M+4))},zx K p->zx K p.reverse:=by
   intro p;induction p with
   | nil=>intro _;trivial
   | cons a as ih=>
    intro hp
    cases as with
    | nil=>trivial
    | cons b bs=>
     simp only[List.reverse_cons]
     exact I (by simpa only[List.reverse_cons] using ih hp.2) trivial (by simp) rfl (z1 K hp.1)
 have V3:∀(lo d:ℕ) (KK:lo+d≤M),let L:=List.ofFn (fun t:Fn (d+1)=>zR M (lo+t.1) (by omega))
    L.head? =some (zR M lo (by omega))∧
    L.getLast? =some (zR M (lo+d) KK)∧
    zx K L∧
    (∀ x∈L,3*M+1+lo≤x.1∧x.1≤3*M+1+lo+d):=by
   intro lo d;induction d with
   | zero=>intro KK;simp[zx,zR]
   | succ d ih=>
    intro KK;obtain⟨hh,hl,hc,hm⟩:=ih (by omega)
    set L0:=List.ofFn (fun t:Fn (d+1)=>zR M (lo+t.1) (by omega))
    have qr:List.ofFn (fun t:Fn (d+2)=>zR M (lo+t.1) (by omega))=L0++[zR M (lo+d+1) (by omega)]:=by
      apply List.ext_getElem (by simp[L0])
      intro i Vy _;simp only[B4] at Vy;rw[B1]
      by_cases R8:i<d+1
      · rw[A4 (by simp[L0,R8])];dsimp only[L0];rw[B1]
      · have VO:i=d+1:=by omega
        rw[A5 (by simp[L0];omega)]
        simp[L0,VO,zR,Fin.ext_iff];omega
    rw[qr]
    refine⟨by cases hL:L0 with|nil=>simp[hL] at hh | cons _ _=>simpa[hL] using hh,
      by simp[Nat.add_assoc],I hc trivial hl rfl (WE M hM (lo+d) (by omega)),?_⟩
    intro x hx;rcases List.mem_append.mp hx with K0|hx1
    · have:=hm x K0;omega
    · simp only[List.mem_singleton] at hx1;rw[hx1];simp[zR];omega
 have Xf:∀(a b:Fn (8*M+4)) (j:ℕ) (hj:j<M) (Jy Ju:ℕ) (h₁:Jy<3) (h₂:Ju<3),
    zA M j Jy hj h₁≠a->zA M j Jy hj h₁≠b->
    zA M j Ju hj h₂≠a->zA M j Ju hj h₂≠b->
    q1 K a b (zA M j Jy hj h₁) (zA M j Ju hj h₂):=by
   intro a b j hj Jy Ju h₁ h₂ n1a n1b n2a n2b;obtain⟨Xb,Xt,Rz,_⟩:=q7 M hM j hj
   rcases Jy with _|_|_|Jy<;>rcases Ju with _|_|_|Ju<;>first
    | omega
    | exact D5
    | exact z7 n1a n1b n2a n2b Xb
    | exact z7 n1a n1b n2a n2b (z1 K Xb)
    | exact z7 n1a n1b n2a n2b Xt
    | exact z7 n1a n1b n2a n2b (z1 K Xt)
    | exact z7 n1a n1b n2a n2b Rz
    | exact z7 n1a n1b n2a n2b (z1 K Rz)
 refine q6 K (by change 4≤8*M+4;omega) R ?_ ?_ ?_
 · intro a b;let X:=zA M 0 0 hM (by omega);let x1:=zA M 0 1 hM (by omega)
   let x2:=zA M 0 2 hM (by omega)
   obtain h0|h1|h2:=zz a b [X] [x1] [x2]
     (by simp[X,x1,zA,Fin.ext_iff];omega) (by simp[x1,x2,zA,Fin.ext_iff];omega)
     (by simp[X,x2,zA,Fin.ext_iff];omega)
   · exact⟨X,l 0 0 hM (by omega),(h0 X (by simp)).1,(h0 X (by simp)).2⟩
   · exact⟨x1,l 0 1 hM (by omega),(h1 x1 (by simp)).1,(h1 x1 (by simp)).2⟩
   · exact⟨x2,l 0 2 hM (by omega),(h2 x2 (by simp)).1,(h2 x2 (by simp)).2⟩
 · have Zd:∀(a b:Fn (8*M+4)) (i j:ℕ) (hi:i<M) (hj:j<M),i<j->∀(C B:ℕ) (J:C<3) (o:B<3),
     zA M i C hi J≠a->zA M i C hi J≠b->
     zA M j B hj o≠a->zA M j B hj o≠b->
     q1 K a b (zA M i C hi J) (zA M j B hj o):=by
    intro a b i j hi hj hij C B J o nia nib nja njb;have YG:=q7 M hM i hi;have YJ:=q7 M hM j hj
    obtain⟨S,a7,a8,b4⟩:=Za (3*i+3) (3*j-(3*i+3)) (by omega)
    set Lt:=List.ofFn (fun t:Fn (3*j-(3*i+3)+1)=>zC M (3*i+3+t.1) (by omega))
    let p1:=[zA M i 1 hi (by omega)]++Lt++[zA M j 2 hj (by omega)]
    have Sz:zx K p1:=by
      have h1:zx K ([zA M i 1 hi (by omega)]++Lt):=I trivial a8 rfl S (z1 K YG.2.2.2.2.2.2.2.2.1)
      have WA:([zA M i 1 hi (by omega)]++Lt).getLast? =some (zC M (3*j) (by omega)):=by
        have:3*i+3+(3*j-(3*i+3))=3*j:=by omega
        cases hL:Lt with|nil=>simp[hL] at S | cons _ _=>simpa[hL,this] using a7
      exact I h1 trivial WA rfl YJ.2.2.2.2.2.2.2.2.2.2.2
    obtain⟨T,b1,a3,a9⟩:=V3 (i+1) (j-(i+1)) (by omega)
    set Lb:=List.ofFn (fun t:Fn (j-(i+1)+1)=>zR M (i+1+t.1) (by omega))
    let p2:=[zA M i 0 hi (by omega)]++Lb++[zA M j 0 hj (by omega)]
    have R0:zx K p2:=by
      have h1:zx K ([zA M i 0 hi (by omega)]++Lb):=I trivial a3 rfl T (z1 K YG.2.2.2.2.2.2.2.1)
      have WA:([zA M i 0 hi (by omega)]++Lb).getLast? =some (zR M j (by omega)):=by
        have:i+1+(j-(i+1))=j:=by omega
        cases hL:Lb with|nil=>simp[hL] at T | cons _ _=>simpa[hL,this] using b1
      exact I h1 trivial WA rfl YJ.2.2.2.2.2.2.1
    obtain⟨b5,a5,b3,a4⟩:=Za 0 (3*i) (by omega)
    set Ll:=(List.ofFn (fun t:Fn (3*i+1)=>zC M (0+t.1) (by omega))).reverse
    obtain⟨b2,a2,b0,a6⟩:=Za (3*j+3) (3*M-(3*j+3)) (by omega)
    set Lr:=(List.ofFn (fun t:Fn (3*M-(3*j+3)+1)=>zC M (3*j+3+t.1) (by omega))).reverse
    let p3:=((([zA M i 2 hi (by omega)]++Ll)++[jG M])++Lr)++[zA M j 1 hj (by omega)]
    have Ro:Ll≠[]:=by simp[Ll]
    have G7:Lr≠[]:=by simp[Lr]
    have SN:Ll.head? =some (zC M (3*i) (by omega)):=by rw[List.head?_reverse];simpa using a5
    have SP:Ll.getLast? =some (zC M 0 (by omega)):=by rw[List.getLast?_reverse];exact b5
    have SM:Lr.head? =some (zC M (3*M) (by omega)):=by
      have QO:3*j+3+(3*M-(3*j+3))=3*M:=by omega
      rw[List.head?_reverse];simpa[QO] using a2
    have SE:Lr.getLast? =some (zC M (3*j+3) (by omega)):=by rw[List.getLast?_reverse];exact b2
    have bi:zx K p3:=by
      have c1:zx K ([zA M i 2 hi (by omega)]++Ll):=I trivial (Zj b3) rfl SN
         (z1 K YG.2.2.2.2.2.2.2.2.2.2.2)
      have c2:zx K (([zA M i 2 hi (by omega)]++Ll)++[jG M]):=
        I c1 trivial (by rw[List.getLast?_append_of_ne_nil _ Ro];exact SP)
          rfl (z1 K Rm)
      have c3:zx K ((([zA M i 2 hi (by omega)]++Ll)++[jG M])++Lr):=
        I c2 (Zj b0) (by simp[List.getLast?_cons,List.getLast?_append]) SM (z1 K bU)
      exact I c3 trivial (by rw[List.getLast?_append_of_ne_nil _ G7];exact SE)
        rfl YJ.2.2.2.2.2.2.2.2.1
    have WL:∀ x∈p1,x.1=4*M+4+4*i+1∨x.1=4*M+4+4*j+2∨(3*i+3≤x.1∧x.1≤3*j):=by
      intro x hx;simp only[p1,List.mem_append,List.mem_singleton] at hx
      rcases hx with(rfl|hxt)|rfl
      · exact El rfl
      · have:=b4 x hxt;exact Em (Em ⟨by omega,by omega⟩)
      · exact Em (El rfl)
    have WZ:∀ x∈p2,x.1=4*M+4+4*i∨x.1=4*M+4+4*j∨(3*M+1+i+1≤x.1∧x.1≤3*M+1+j):=by
      intro x hx;simp only[p2,List.mem_append,List.mem_singleton] at hx
      rcases hx with(rfl|hxb)|rfl
      · exact El rfl
      · have:=a9 x hxb;exact Em (Em ⟨by omega,by omega⟩)
      · exact Em (El rfl)
    have WK:∀ x∈p3,x.1=4*M+4+4*i+2∨x.1=4*M+4+4*j+1∨x.1=4*M+2∨x.1≤3*i∨(3*j+3≤x.1∧x.1≤3*M):=by
      intro x hx;simp only[p3,Ll,Lr,List.mem_append,List.mem_singleton,List.mem_reverse] at hx
      rcases hx with(((rfl|d1)|rfl)|d2)|rfl
      · exact El rfl
      · have:=a4 x d1;omega
      · exact Em (Em (El rfl))
      · have:=a6 x d2;omega
      · exact Em (El rfl)
    have Z5:∀(q:Ls (Fn (8*M+4))) (Z aj:ℕ) (Q:Z<3) (P:aj<3),
       q.head? =some (zA M i Z hi Q)->q.getLast? =some (zA M j aj hj P)->
       zA M i Z hi Q∈q->zA M j aj hj P∈q->
       zx K q->(∀ x∈q,x≠a∧x≠b)->
       q1 K a b (zA M i C hi J) (zA M j B hj o):=by
      intro q Z aj Q P qh ql mi mj qc qa
      exact D7 (Xf a b i hi C Z J Q nia nib (qa _ mi).1 (qa _ mi).2)
       (D7 (qQ qh ql qc qa) (Xf a b j hj aj B P o (qa _ mj).1 (qa _ mj).2 nja njb))
    rcases zz a b p1 p2 p3
      (fun x h1 h2=>by have:=WL x h1;have:=WZ x h2;omega)
      (fun x h2 h3=>by have:=WZ x h2;have:=WK x h3;omega)
      (fun x h1 h3=>by have:=WL x h1;have:=WK x h3;omega) with WX|ha2|gg
    · exact Z5 p1 1 2 (by omega) (by omega) rfl (by simp[p1,List.getLast?_cons,
       List.getLast?_append]) (by simp[p1])
       (by simp[p1]) Sz WX
    · exact Z5 p2 0 0 (by omega) (by omega) rfl (by simp[p2,List.getLast?_cons,
       List.getLast?_append]) (by simp[p2])
       (by simp[p2]) R0 ha2
    · exact Z5 p3 2 1 (by omega) (by omega) rfl (by simp[p3,List.getLast?_cons,
       List.getLast?_append]) (by simp[p3])
       (by simp[p3]) bi gg
   intro a b ys yt YO XB n1a n1b n2a n2b;set i:=(ys.1-(4*M+4))/4;set C:=(ys.1-(4*M+4))%4
   set j:=(yt.1-(4*M+4))/4;set B:=(yt.1-(4*M+4))%4;have hi:i<M:=by have:=ys.2;have:=YO.1;omega
   have hj:j<M:=by have:=yt.2;have:=XB.1;omega
   have J:C<3:=YO.2;have o:B<3:=XB.2;have Q2:ys=zA M i C hi J:=fx (by simp[zA];have:=YO.1;omega)
   have Zs:yt=zA M j B hj o:=fx (by simp[zA];have:=XB.1;omega)
   rw[Q2] at n1a n1b ⊢;rw[Zs] at n2a n2b ⊢;rcases lt_trichotomy i j with jW|qr|hgt
   · exact Zd a b i j hi hj jW C B J o n1a n1b n2a n2b
   · have Gl:zA M j B hj o=zA M i B hi o:=fx (by dsimp[zA];rw[qr])
     exact Gl▸Xf a b i hi C B J o n1a n1b (Gl▸n2a) (Gl▸n2b)
   · exact ya (Zd a b j i hj hi hgt B C o J n2a n2b n1a n1b)
 · have G:∀(u:Fn (8*M+4)) (jT t₁ t₂:Ls (Fn (8*M+4))) (jy e₁ e₂:Fn (8*M+4)),
    jT.getLast? =some jy->t₁.getLast? =some e₁->t₂.getLast? =some e₂->
    R jy->R e₁->R e₂->
    zx K (u ::jT)->zx K (u ::t₁)->zx K (u ::t₂)->
    (∀ x,x∈jT->x∈t₁->x.1≠x.1)->
    (∀ x,x∈t₁->x∈t₂->x.1≠x.1)->
    (∀ x,x∈jT->x∈t₂->x.1≠x.1)->
    ∃(jt j3 yu:Ls (Fn (8*M+4))) (f₀ f₁ f₂:Fn (8*M+4)),
     jt.getLast? =some f₀∧j3.getLast? =some f₁∧yu.getLast? =some f₂∧
     R f₀∧R f₁∧R f₂∧
     zx K (u ::jt)∧zx K (u ::j3)∧zx K (u ::yu)∧
     (∀ x,x∈jt->x∈j3->False)∧(∀ x,x∈j3->x∈yu->False)∧
     (∀ x,x∈jt->x∈yu->False):=
    fun u jT t₁ t₂ jy e₁ e₂ l0 l1 l2 r0 r1 r2 c0 c1 c2 d01 d12 d02=>
     ⟨jT,t₁,t₂,jy,e₁,e₂,l0,l1,l2,r0,r1,r2,c0,c1,c2,
      fun x a b=>d01 x a b rfl,fun x a b=>d12 x a b rfl,fun x a b=>d02 x a b rfl⟩
   have yO:M-1<M:=by omega
   have Yv:=q7 M hM 0 hM;have gL:=q7 M hM (M-1) yO
   have Rp:zC M (3*(M-1)+3) (by omega)=zC M (3*M) (Ej _):=fx (by simp[zC];omega)
   have Rq:zR M (M-1+1) (by omega)=zR M M (Ej M):=fx (by simp[zR];omega)
   have Y:K.Adj (zC M (3*M) (Ej _)) (zA M (M-1) 1 yO (by omega)):=Rp▸gL.2.2.2.2.2.2.2.2.1
   have V8:K.Adj (zR M M (Ej M)) (zA M (M-1) 0 yO (by omega)):=Rq▸gL.2.2.2.2.2.2.2.1;intro u U
   have O:∀ a b:Ls (Fn (8*M+4)),(∀ p∈a.map Fin.val,∀ q∈b.map Fin.val,p≠q)->∀ x,x∈a->x∈b->x.1≠x.1:=
     fun _ _ H x h1 h2=>(H x.1 (List.mem_map_of_mem h1) x.1 (List.mem_map_of_mem h2) rfl).elim
   by_cases hT:u.1≤3*M
   · by_cases fh:u.1=0
     · have hu:u=zC M 0 (A2 _):=fx fh;rw[hu]
       refine G _ [zA M 0 2 hM (by omega)] [zR M 0 (A2 _),zA M 0 0 hM (by omega)]
         [jG M,zC M (3*M) (Ej _),zA M (M-1) 1 yO (by omega)]
         _ _ _ rfl rfl rfl (l 0 2 hM (by omega)) (l 0 0 hM (by omega)) (l (M-1) 1 yO (by omega))
         ⟨Yv.2.2.2.2.2.2.2.2.2.2.2,trivial⟩
         ⟨qX M hM 0 (A2 _),Yv.2.2.2.2.2.2.1,trivial⟩
         ⟨z1 K Rm,z1 K bU,Y,trivial⟩ ?_ ?_ ?_ <;>
          (apply O;simp only[List.map_cons,List.map_nil,C1,C2,or_false,
             forall_eq_or_imp,forall_eq];dsimp only[zA,zR,zC,jG,jP,jh];omega)
     · by_cases d3:u.1=3*M
       · have hu:u=zC M (3*M) (Ej _):=fx d3;rw[hu]
         refine G _ [zA M (M-1) 1 yO (by omega)] [zR M M (Ej M),zA M (M-1) 0 yO (by omega)]
           [jG M,zC M 0 (A2 _),zA M 0 2 hM (by omega)]
           _ _ _ rfl rfl rfl (l (M-1) 1 yO (by omega)) (l (M-1) 0 yO (by omega)) (l 0 2 hM (by
            omega))
           ⟨Y,trivial⟩ ⟨qX M hM M (Ej M),V8,trivial⟩
           ⟨bU,Rm,Yv.2.2.2.2.2.2.2.2.2.2.2,trivial⟩ ?_ ?_ ?_ <;>
            (apply O;simp only[List.map_cons,List.map_nil,C1,C2,or_false,
               forall_eq_or_imp,forall_eq];dsimp only[zA,zR,zC,jG,jP,jh];omega)
       · set j:=u.1/3;have hj:j<M:=by omega
         have o:=q7 M hM j hj;rcases S5:u.1%3 with _|_|_|r
         · have Qc:j-1<M:=(by dsimp only[j];omega)
           have GV:=q7 M hM (j-1) Qc
           have hu:u=zC M (3*j) (by dsimp only[j];omega):=fx (by dsimp[zC,j];omega);rw[hu]
           have jO:K.Adj (zC M (3*j) (by omega)) (zA M (j-1) 1 Qc (by omega)):=by
             have he:zC M (3*(j-1)+3) (by dsimp only[j];omega)=zC M (3*j) (by dsimp only[j];omega):=
               fx (by dsimp[zC,j];omega)
             exact he▸GV.2.2.2.2.2.2.2.2.1
           refine G _ [zA M j 2 hj (by omega)] [zA M (j-1) 1 Qc (by omega)]
             [zR M j (by omega),zA M j 0 hj (by omega)] _ _ _ rfl rfl rfl
             (l j 2 hj (by omega)) (l (j-1) 1 Qc (by omega)) (l j 0 hj (by omega))
             ⟨o.2.2.2.2.2.2.2.2.2.2.2,trivial⟩ ⟨jO,trivial⟩
             ⟨qX M hM j (by omega),o.2.2.2.2.2.2.1,trivial⟩ ?_ ?_ ?_ <;>
              (apply O;simp only[List.map_cons,List.map_nil,C1,C2,or_false,
                 forall_eq_or_imp,forall_eq];dsimp only[zA,zR,zC,jG,jP,jh];omega)
         · have hu:u=zC M (3*j+1) (by dsimp only[j];omega):=fx (by dsimp[zC,j];omega);rw[hu]
           refine G _ [zA M j 2 hj (by omega)] [zC M (3*j+2) (by omega),zA M j 1 hj (by omega)]
             [zC M (3*j) (by omega),zR M j (by omega),zA M j 0 hj (by omega)]
             _ _ _ rfl rfl rfl (l j 2 hj (by omega)) (l j 1 hj (by omega)) (l j 0 hj (by omega))
             ⟨o.2.2.2.2.2.2.2.2.2.2.1,trivial⟩
             ⟨yG M hM (3*j+1) (by omega),o.2.2.2.2.2.2.2.2.2.1,trivial⟩
             ⟨z1 K (yG M hM (3*j) (by omega)),
               qX M hM j (by omega),o.2.2.2.2.2.2.1,trivial⟩ ?_ ?_ ?_ <;>
                (apply O;simp only[List.map_cons,List.map_nil,C1,C2,or_false,
                   forall_eq_or_imp,forall_eq];dsimp only[zA,zR,zC,jG,jP,jh];omega)
         · have hu:u=zC M (3*j+2) (by dsimp only[j];omega):=fx (by dsimp[zC,j];omega);rw[hu]
           refine G _ [zA M j 1 hj (by omega)] [zC M (3*j+1) (by omega),zA M j 2 hj (by omega)]
             [zC M (3*j+3) (by omega),zR M (j+1) (by omega),zA M j 0 hj (by omega)]
             _ _ _ rfl rfl rfl (l j 1 hj (by omega)) (l j 2 hj (by omega)) (l j 0 hj (by omega))
             ⟨o.2.2.2.2.2.2.2.2.2.1,trivial⟩
             ⟨z1 K (yG M hM (3*j+1) (by omega)),o.2.2.2.2.2.2.2.2.2.2.1,trivial⟩
             ⟨yG M hM (3*j+2) (by omega),
               qX M hM (j+1) (by omega),o.2.2.2.2.2.2.2.1,trivial⟩ ?_ ?_ ?_ <;>
                (apply O;simp only[List.map_cons,List.map_nil,C1,C2,or_false,
                   forall_eq_or_imp,forall_eq];dsimp only[zA,zR,zC,jG,jP,jh];omega)
         · omega
   · by_cases hB:u.1≤4*M+1
     · set j:=u.1-(3*M+1)
       by_cases Qs:j=0
       · have hu:u=zR M 0 (A2 _):=fx (by simp[zR];omega);rw[hu]
         refine G _ [zA M 0 0 hM (by omega)] [zC M 0 (A2 _),zA M 0 2 hM (by omega)]
           [jP M,zR M M (Ej M),zC M (3*M) (Ej _),zA M (M-1) 1 yO (by omega)]
           _ _ _ rfl rfl rfl (l 0 0 hM (by omega)) (l 0 2 hM (by omega)) (l (M-1) 1 yO (by omega))
           ⟨Yv.2.2.2.2.2.2.1,trivial⟩
           ⟨z1 K (qX M hM 0 (A2 _)),Yv.2.2.2.2.2.2.2.2.2.2.2,trivial⟩
           ⟨KO,GP,z1 K (qX M hM M (Ej M)),Y,trivial⟩
           ?_ ?_ ?_ <;>
            (apply O;simp only[List.map_cons,List.map_nil,C1,C2,or_false,
               forall_eq_or_imp,forall_eq];dsimp only[zA,zR,zC,jG,jP,jh];omega)
       · by_cases Ko:j=M
         · have hu:u=zR M M (Ej M):=fx (by simp[zR];omega);rw[hu]
           refine G _ [zA M (M-1) 0 yO (by omega)] [zC M (3*M) (Ej _),zA M (M-1) 1 yO (by omega)]
             [jP M,zR M 0 (A2 _),zC M 0 (A2 _),zA M 0 2 hM (by omega)]
             _ _ _ rfl rfl rfl (l (M-1) 0 yO (by omega)) (l (M-1) 1 yO (by omega)) (l 0 2 hM (by
              omega))
             ⟨V8,trivial⟩
             ⟨z1 K (qX M hM M (Ej M)),Y,trivial⟩
             ⟨z1 K GP,z1 K KO,z1 K (qX M hM 0 (A2 _)),Yv.2.2.2.2.2.2.2.2.2.2.2,trivial⟩ ?_ ?_ ?_ <;>
              (apply O;simp only[List.map_cons,List.map_nil,C1,C2,or_false,
                 forall_eq_or_imp,forall_eq];dsimp only[zA,zR,zC,jG,jP,jh];omega)
         · have hj:j<M:=by dsimp only[j];omega
           have Qc:j-1<M:=by dsimp only[j];omega
           have o:=q7 M hM j hj;have GV:=q7 M hM (j-1) Qc
           have hu:u=zR M j (by omega):=fx (by simp[zR];omega);rw[hu]
           have jO:K.Adj (zR M j (by omega)) (zA M (j-1) 0 Qc (by omega)):=by
             have he:zR M (j-1+1) (by omega)=zR M j (by omega):=fx (by simp[zR];omega)
             exact he▸GV.2.2.2.2.2.2.2.1
           refine G _ [zA M j 0 hj (by omega)] [zA M (j-1) 0 Qc (by omega)]
             [zC M (3*j) (by omega),zA M j 2 hj (by omega)] _ _ _ rfl rfl rfl
             (l j 0 hj (by omega)) (l (j-1) 0 Qc (by omega)) (l j 2 hj (by omega))
             ⟨o.2.2.2.2.2.2.1,trivial⟩ ⟨jO,trivial⟩
             ⟨z1 K (qX M hM j (by omega)),o.2.2.2.2.2.2.2.2.2.2.2,trivial⟩ ?_ ?_ ?_ <;>
              (apply O;simp only[List.map_cons,List.map_nil,C1,C2,or_false,
                 forall_eq_or_imp,forall_eq];dsimp only[zA,zR,zC,jG,jP,jh];omega)
     · by_cases hP:u.1=4*M+2
       · have hu:u=jG M:=fx hP;rw[hu]
         refine G _ [zC M 0 (A2 _),zA M 0 2 hM (by omega)]
           [zC M (3*M) (Ej _),zA M (M-1) 1 yO (by omega)]
           [jP M,zR M 0 (A2 _),zA M 0 0 hM (by omega)]
           _ _ _ rfl rfl rfl (l 0 2 hM (by omega)) (l (M-1) 1 yO (by omega)) (l 0 0 hM (by omega))
           ⟨Rm,Yv.2.2.2.2.2.2.2.2.2.2.2,trivial⟩ ⟨z1 K bU,Y,trivial⟩
           ⟨gR,z1 K KO,Yv.2.2.2.2.2.2.1,trivial⟩ ?_ ?_ ?_ <;>
            (apply O;simp only[List.map_cons,List.map_nil,C1,C2,or_false,
               forall_eq_or_imp,forall_eq];dsimp only[zA,zR,zC,jG,jP,jh];omega)
       · by_cases hQ:u.1=4*M+3
         · have hu:u=jP M:=fx hQ;rw[hu]
           refine G _ [zR M 0 (A2 _),zA M 0 0 hM (by omega)]
             [jG M,zC M 0 (A2 _),zA M 0 2 hM (by omega)]
             [zR M M (Ej M),zC M (3*M) (Ej _),zA M (M-1) 1 yO (by omega)]
             _ _ _ rfl rfl rfl (l 0 0 hM (by omega)) (l 0 2 hM (by omega)) (l (M-1) 1 yO (by omega))
             ⟨z1 K KO,Yv.2.2.2.2.2.2.1,trivial⟩
             ⟨z1 K gR,Rm,Yv.2.2.2.2.2.2.2.2.2.2.2,trivial⟩
             ⟨GP,z1 K (qX M hM M (Ej M)),Y,trivial⟩
             ?_ ?_ ?_ <;>
              (apply O;simp only[List.map_cons,List.map_nil,C1,C2,or_false,
                 forall_eq_or_imp,forall_eq];dsimp only[zA,zR,zC,jG,jP,jh];omega)
         · let j:=(u.1-(4*M+4))/4;have hj:j<M:=by have gl:u.1<8*M+4:=u.2;dsimp only[j];omega
           have gg:(u.1-(4*M+4))%4=3:=by have:¬(4*M+4≤u.1∧(u.1-(4*M+4))%4<3):=U;omega
           have hu:u=jh M j hj:=fx (by simp[jh];omega);rw[hu];have o:=q7 M hM j hj
           refine G _ [zA M j 0 hj (by omega)] [zA M j 1 hj (by omega)]
             [zA M j 2 hj (by omega)] _ _ _ rfl rfl rfl
             (l j 0 hj (by omega)) (l j 1 hj (by omega)) (l j 2 hj (by omega))
             ⟨o.2.2.2.1,trivial⟩ ⟨o.2.2.2.2.1,trivial⟩ ⟨o.2.2.2.2.2.1,trivial⟩
             ?_ ?_ ?_ <;>
              (intro x a b;simp only[List.mem_singleton] at a b;rw[a] at b;simp[zA] at b)
private lemma pBpS (M : ℕ) (hM : 6 ≤ M) :
 let K:=sLd M (by omega)
 K.numVertices=8*M+4∧K.numEdges=17*M+6∧K.numFaces=9*M+3∧
   K.IsWeinbaumDiskShape∧K.IsSimple3ConnectedPolyhedral∧
   (∃ W:Aj K,W.perimeter=12*M+1)∧
   ¬K.IsOneRelatorRealizable:=by
 have o:1≤M:=by omega
 set K:=sLd M o
 have Jz:∀ j r (hj:j<M) (hr:r<17),(17*j+r<17*M)∧(17*j+r)/17=j∧(17*j+r)%17=r:=
  fun j r hj hr=>⟨by omega,by omega,by omega⟩
 have b8:∀ j q (hj:j<M) (hq:q<9),(9*j+q<9*M)∧(9*j+q)/9=j∧(9*j+q)%9=q:=
  fun j q hj hq=>⟨by omega,by omega,by omega⟩
 have Zb:∀ v:Fn K.numVertices,3≤K.vertexDegree v:=by
  intro v;rw[show K.vertexDegree v=(zp M o v).length from zc.qvd1 (jS M o) v];dsimp only[zp]
  split_ifs with hT Ve U5 hB Qs Ko hP hQ
  · simp
  · simp
  · set r:=v.1%3;have:r<3:=by omega
    rcases r with _|_|_|r<;>first|omega|simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · set a:=(v.1-(4*M+4))%4;have:a<4:=by omega
    rcases a with _|_|_|_|a<;>first|omega|simp
 have Yg:K.IsWeinbaumDiskShape:=⟨fun v hv=>by have:=Zb v;omega,fun v hv=>by have:=Zb v;omega,
   fun f d₁ d₂ h₁ h₂ hs=>zc.qfi1 (jS M o) (some f)
     (yv M o (some f)) h₁ h₂ hs⟩
 have SC:∀ d:Fn K.numEdges×Bool,K.src d≠K.dst d:=by
  rintro⟨e,b⟩ h
  have hv:(zu M e).1.1≠(zu M e).2.1:=by
   dsimp only[zu];split_ifs with jW
   · have hj:e.1/17<M:=by omega
     have RF:e.1%17<17:=by omega
     rcases hr:e.1%17 with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_<;>
      first|omega|(simp only[zR,zC,zA,jh];omega)
   · have h6:e.1-17*M<6:=by have:=e.2;omega
     rcases hs:e.1-17*M with _|_|_|_|_|_|_<;>first|omega|(simp only[zR,zC,jG,jP];omega)
  cases b
  · exact hv (cA Fin.val h)
  · exact hv (cA Fin.val h).symm
 have YQ:K.IsSimple3ConnectedPolyhedral:={
   loop_free:=SC
   no_parallel_edges:=fun _ _ hs hd=>zc.qnp1 (jS M o) (Yp M o) hs hd,min_degree_three:=Zb
   simple_outer:=fun d₁ d₂ h₁ h₂ hs=>zc.qfi1 (jS M o) none (yv M o none) h₁ h₂ hs
   three_connected:=yo M o}
 have Gh:∀(f:Fn (9*M+3)) (w:Fn (17*M+6)->ℕ),
  ∑ d∈Finset.univ.filter (fun d=>K.leftFace d=some f),w d.1=
   ((zg M o (some f)).map (fun d=>w d.1)).sum:=
  fun f w=>zc.qfs1 (jS M o) f w
 have P:∀{m:ℕ} (g:Fn m->ℕ),(List.ofFn g).sum=∑ i:Fn m,g i:=by
  intro m;induction m with
  | zero=>intro _;simp
  | succ m ih=>
   intro g;rw[List.ofFn_succ,Cr,ih];have h0:(0:Fn (m+1))∈(Finset.univ:Fs (Fn (m+1))):=Ay _
   rw[←Finset.add_sum_erase _ _ h0];congr 1
   refine Finset.sum_bij (fun(i:Fn m) _=> i.succ)
    (fun i _=>Finset.mem_erase.mpr ⟨Fin.succ_ne_zero i,Ay _⟩)
    (fun _ _ _ _ h=>Fin.succ_injective _ h)
    (fun j hj=>by
     have jo:j≠0:=(Finset.mem_erase.mp hj).1
     have Qs:j.1≠0:=fun h=>jo (fx h);exact⟨⟨j.1-1,by omega⟩,Ay _,fx (by dsimp;omega)⟩)
    (fun _ _=>rfl)
 have G:∀{n:ℕ} (g:Fn (n+1)->ℕ),∑ i:Fn (n+1),g i=g 0+∑ i:Fn n,g i.succ:=by
  intro n g;rw[←Finset.add_sum_erase _ _ (Ay (0:Fn (n+1)))]
  refine cA (g 0+ ·) (Finset.sum_bij (fun(i:Fn n) _=> i.succ)
   (fun i _=>Finset.mem_erase.mpr ⟨Fin.succ_ne_zero i,Ay _⟩)
   (fun _ _ _ _ h=>Fin.succ_injective _ h)
   (fun j hj=>by
    have Qs:j.1≠0:=fun h=>(Finset.mem_erase.mp hj).1 (fx h)
    exact⟨⟨j.1-1,by omega⟩,Ay _,fx (by dsimp;omega)⟩)
   (fun _ _=>rfl)).symm
 have V7:∀{n:ℕ} (a:ℕ) (g:Fn n->ℕ),a*∑ x:Fn n,g x=∑ x:Fn n,a*g x:=by
  intro n;induction n with
  | zero=>intro a g;simp
  | succ n ih=>intro a g;rw[G,G,Nat.mul_add,ih]
 let ew:Fn (17*M+6)->ℕ:=fun e=>if e.1<17*M then match e.1%17 with
   | 0=>2|1=>2|3=>2| 2=>1|4=>1|11=>1|12=>1|13=>1| 6=>6*M-1|8=>6*M-1|10=>6*M-1| _=>6*M
  else match e.1-17*M with
   | 0=>1|1=>1|2=>7*M|3=>1|4=>10*M|_=>12*M-2
 have Rd:∀ j (hj:j<M),ew (qM M j hj).1=1:=by
  intro j hj;dsimp only[qM];split_ifs with h1
  · simp[ew,zm,zl]
  · simp[ew,zr]
 have Kw:∀ e,0<ew e:=by
  intro e;dsimp only[ew];split_ifs with jW
  · have RF:e.1%17<17:=by omega
    rcases hr:e.1%17 with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_<;>first|omega|(simp only;omega)
  · have h6:e.1-17*M<6:=by have:=e.2;omega
    rcases hs:e.1-17*M with _|_|_|_|_|_|_<;>first|omega|(simp only;omega)
 have VW:∀ f:Fn (9*M+3),∑ d∈Finset.univ.filter (fun d=>K.leftFace d=some f),ew d.1=12*M+1:=by
  intro f;rw[Gh f ew];dsimp only[zg];split_ifs with hf
  · set j:=f.1/9;have hj:j<M:=by omega
    have:f.1%9<9:=by omega
    rcases hq:f.1%9 with _|_|_|_|_|_|_|_|_|q<;>first|omega |(simp[ew,zm,zl,Rd];omega)
  · have h3:f.1-9*M<3:=by have:=f.2;omega
    rcases hs:f.1-9*M with _|_|_|s
    · simp only;rw[List.map_ofFn,P,G,G]
      have Ku:∀ k (hk:k<3*M),ew (zG M k hk).1=if k%3=1 then 1 else 2:=by
       intro k hk;have S5:k%3=0∨k%3=1∨k%3=2:=by omega
       rcases S5 with hr|hr|hr<;>simp[zG,hr,ew,zh,Jz (k/3) _ (by omega)]
      have J:∑ i:Fn (3*M),ew (zG M i.1 i.2).1=5*M:=by
       have h1:∑ i:Fn (3*M),ew (zG M i.1 i.2).1=∑ k∈Finset.range (3*M),(if k%3=1 then 1 else 2):=by
        rw[←Fin.sum_univ_eq_sum_range];exact Bf rfl (fun i _=>Ku i.1 i.2)
       rw[h1]
       have T:∀ n:ℕ,∑ k∈Finset.range (3*n),(if k%3=1 then 1 else 2)=5*n:=by
        intro n;induction n with
        | zero=>simp
        | succ n ih=>
         rw[show 3*(n+1)=3*n+1+1+1 by omega,Finset.sum_range_succ,
          Finset.sum_range_succ,Finset.sum_range_succ,ih]
         have h0:(3*n)%3=0:=by omega
         have h1':(3*n+1)%3=1:=by omega
         have h2:(3*n+2)%3=2:=by omega
         simp[h0,h1',h2];omega
       exact T M
      simp only[Function.comp_apply,C9,↓reduceIte,Fin.val_succ,
       Nat.succ_ne_zero,add_eq_right,ew,zr,show ¬(17*M+2<17*M) by omega,
       show ¬(17*M+1<17*M) by omega,show 17*M+2-17*M=2 by omega,
       show 17*M+1-17*M=1 by omega]
      convert show 7*M+(1+5*M)=12*M+1 by omega using 3
      rw[←J];refine Bf rfl (fun i _=> ?_);have qr:i.1+1+1-2=i.1:=by omega
      exact cA (fun d:Fn (17*M+6)×Bool=>ew d.1) (by simp only[qr])
    · simp only;rw[List.map_ofFn,P,G,G]
      have J:∑ i:Fn M,ew (zh M (M-1-i.1) 0 (by omega) (by omega))=2*M:=by
        have:∀ i:Fn M,ew (zh M (M-1-i.1) 0 (by omega) (by omega))=2:=fun i=>by
          simp[ew,zm,zl]
        simp[this,Nat.mul_comm]
      simp only[Function.comp_apply,C9,↓reduceIte,Fin.val_succ,
        Nat.succ_ne_zero,add_eq_right,ew,zr,show ¬(17*M+3<17*M) by omega,
        show ¬(17*M+4<17*M) by omega,show 17*M+3-17*M=3 by omega,
        show 17*M+4-17*M=4 by omega]
      convert show 1+(10*M+2*M)=12*M+1 by omega using 3
      rw[←J];refine Bf rfl (fun i _=> ?_);simp[ew,zm,zl]
    · simp[ew,zr,zm,zl];omega
    · omega
 let W:Aj K:=⟨12*M+1,by omega,ew,Kw,VW⟩
 have Uh:¬K.IsOneRelatorRealizable:=by
  rintro⟨R⟩;set L:=R.relLen
  have Qj:∀ f:Fn (9*M+3),((zg M o (some f)).map (fun d=>R.edgeLen d.1)).sum=L:=
   fun f=>(Gh f R.edgeLen).symm.trans (R.face_perimeter f)
  let C:Fn M->ℕ:=fun j=>R.edgeLen (zh M j.1 11 j.2 (by omega))+
   R.edgeLen (zh M j.1 12 j.2 (by omega))+
   R.edgeLen (zh M j.1 13 j.2 (by omega))
  let I:Fn M->ℕ:=fun j=>R.edgeLen (zh M j.1 0 j.2 (by omega))+R.edgeLen (zh M j.1 1 j.2 (by omega))+
   R.edgeLen (zh M j.1 3 j.2 (by omega))
  have VL:∀ j:Fn M,C j<I j:=by
   intro j;have h0:=Qj (qs M j.1 0 j.2 (by omega));have h1:=Qj (qs M j.1 1 j.2 (by omega))
   have h2:=Qj (qs M j.1 2 j.2 (by omega));have h3:=Qj (qs M j.1 3 j.2 (by omega))
   have h4:=Qj (qs M j.1 4 j.2 (by omega));have h5:=Qj (qs M j.1 5 j.2 (by omega))
   simp only[zg,q5,↓reduceDIte,qS,qH,List.map_cons,List.map_nil,
     Cr,List.sum_nil,add_zero] at h0 h1 h2 h3 h4 h5
   have Wd:=R.edgeLen_pos (qM M j.1 j.2).1;have Xx:=R.edgeLen_pos (zh M j.1 2 j.2 (by omega))
   have X5:=R.edgeLen_pos (zh M j.1 4 j.2 (by omega));dsimp only[C,I];omega
  have bX:∑ j:Fn M,(R.edgeLen (zh M j.1 1 j.2 (by omega))+
     R.edgeLen (zh M j.1 3 j.2 (by omega)))<L:=by
   have ht:=Qj (z3 M 0 (by omega))
   simp only[zg,z3,show ¬(9*M+0<9*M) by omega,↓reduceDIte,
     show 9*M+0-9*M=0 by omega,List.map_ofFn,P] at ht
   rw[G,G] at ht;have X3:=R.edgeLen_pos (zr M 2 (by omega))
   have fX:=R.edgeLen_pos (zr M 1 (by omega))
   have VZ:∑ i:Fn (3*M),R.edgeLen (if i.1+2=0 then(zr M 2 (by omega),false)
        else if i.1+2=1 then(zr M 1 (by omega),false)
        else zG M (i.1+2-2) (by omega)).1=
      ∑ k∈Finset.range (3*M),(if h:k<3*M then R.edgeLen (zG M k h).1 else 0):=by
     rw[←Fin.sum_univ_eq_sum_range];refine Bf rfl (fun i _=> ?_);simp[i.2]
   have T:∀ n (hn:n≤M),∑ j∈Finset.range n,(if hj:j<M then
       R.edgeLen (zh M j 1 hj (by omega))+R.edgeLen (zh M j 3 hj (by omega)) else 0)≤
      ∑ k∈Finset.range (3*n),(if h:k<3*M then R.edgeLen (zG M k h).1 else 0):=by
     intro n;induction n with
     | zero=>intro _;simp
     | succ n ih=>
      intro hn;have Q:n<M:=by omega
      rw[Finset.sum_range_succ,Ed Q,show 3*(n+1)=3*n+1+1+1 by omega,
       Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,
       Ed (by omega),Ed (by omega),Ed (by omega)]
      have jO:=ih (by omega)
      have dq:zG M (3*n) (by omega)=(zh M n 3 Q (by omega),true):=by
        simp[zG,show(3*n)/3=n by omega,show(3*n)%3=0 by omega]
      have R4:zG M (3*n+2) (by omega)=(zh M n 1 Q (by omega),true):=by
        simp[zG,show(3*n+2)/3=n by omega,show(3*n+2)%3=2 by omega]
      have Xt:3*n+1+1=3*n+2:=by omega
      have dG:∀ h,R.edgeLen (zG M (3*n+1+1) h).1=R.edgeLen (zh M n 1 Q (by omega)):=by
        simp only[Xt];intro _;exact cA (fun d=>R.edgeLen d.1) R4
      have fK:=R.edgeLen_pos (zG M (3*n+1) (by omega)).1;simp only[dq,dG];omega
   have KL:∑ j:Fn M,(R.edgeLen (zh M j.1 1 j.2 (by omega))+R.edgeLen (zh M j.1 3 j.2 (by omega)))=
      ∑ j∈Finset.range M,(if hj:j<M then R.edgeLen (zh M j 1 hj (by omega))+
          R.edgeLen (zh M j 3 hj (by omega)) else 0):=by
     rw[←Fin.sum_univ_eq_sum_range];exact Bf rfl (fun j _=>by simp[j.2])
   have KN:=T M (Ej M);rw[←KL,←VZ] at KN
   have Sw:∑ x:Fn (3*M),R.edgeLen (if x.1+1+1=1 then(zr M 1 (by omega),false)
        else zG M (x.1+1+1-2) (by omega)).1=
      ∑ i:Fn (3*M),R.edgeLen (if i.1+2=0 then(zr M 2 (by omega),false)
        else if i.1+2=1 then(zr M 1 (by omega),false)
        else zG M (i.1+2-2) (by omega)).1:=
     Bf rfl (fun i _=>by
      simp only[show i.1+1+1≠1 by omega,Nat.add_eq_zero_iff,
       OfNat.ofNat_ne_zero,and_false,↓reduceIte])
   simp only[Function.comp_apply,C9,↓reduceIte,Fin.val_succ,Nat.succ_ne_zero] at ht
   rw[Sw] at ht;omega
  have dh:∑ j:Fn M,R.edgeLen (zh M j.1 0 j.2 (by omega))<L:=by
    have hb:=Qj (z3 M 1 (by omega))
    simp only[zg,z3,show ¬(9*M+1<9*M) by omega,↓reduceDIte,
      show 9*M+1-9*M=1 by omega,List.map_ofFn,P] at hb
    rw[G,G] at hb;have X3:=R.edgeLen_pos (zr M 3 (by omega))
    have fX:=R.edgeLen_pos (zr M 4 (by omega))
    have VI:∑ i:Fn M,R.edgeLen (zh M (M-1-i.1) 0 (by omega) (by omega))=
       ∑ j:Fn M,R.edgeLen (zh M j.1 0 j.2 (by omega)):=by
      let a1:Fn M≃Fn M:={
        toFun:=fun i=>⟨M-1-i.1,by omega⟩
        invFun:=fun i=>⟨M-1-i.1,by omega⟩,left_inv:=fun i=>fx (by dsimp only;omega)
        right_inv:=fun i=>fx (by dsimp only;omega)}
      exact Equiv.sum_comp a1 (fun j:Fn M=>R.edgeLen (zh M j.1 0 j.2 (by omega)))
    have J:∑ x:Fn M,R.edgeLen (if x.1+1+1=1 then(zr M 4 (by omega),false)
         else(zh M (M-1-(x.1+1+1-2)) 0 (by omega) (by omega),true)).1=
       ∑ i:Fn M,R.edgeLen (zh M (M-1-i.1) 0 (by omega) (by omega)):=
      Bf rfl (fun i _=>by rw[Ea (by omega)];simp only[show i.1+1+1-2=i.1 by omega])
    simp only[Function.comp_apply,C9,↓reduceIte,Fin.val_succ,Nat.succ_ne_zero] at hb
    rw[J,VI] at hb;omega
  have bC:∑ j:Fn M,C j<2*L:=by
    have h1:∑ j:Fn M,C j≤∑ j:Fn M,I j:=Finset.sum_le_sum (fun j _=>Bu (VL j))
    have h2:∑ j:Fn M,I j=(∑ j:Fn M,R.edgeLen (zh M j.1 0 j.2 (by omega)))+
       ∑ j:Fn M,(R.edgeLen (zh M j.1 1 j.2 (by omega))+R.edgeLen (zh M j.1 3 j.2 (by omega))):=by
      simp only[I,←En,add_assoc]
    omega
  obtain⟨j,B⟩:∃ j:Fn M,3*C j<L:=by
    by_contra hno;have hall:∀ j:Fn M,L≤3*C j:=fun j=>Nat.not_lt.mp (fun h=>hno ⟨j,h⟩)
    have Vq:M*L≤3*∑ j:Fn M,C j:=by
     calc M*L=∑ _:Fn M,L:=by simp
      _ ≤ ∑ j:Fn M,3*C j:=Finset.sum_le_sum (fun j _=>hall j)
      _ = 3*∑ j:Fn M,C j:=(V7 3 C).symm
    have b9:6*L≤M*L:=Nat.mul_le_mul_right L hM;omega
  have a0:=Qj (qs M j.1 6 j.2 (by omega));have U:=Qj (qs M j.1 7 j.2 (by omega))
  have Z:=Qj (qs M j.1 8 j.2 (by omega))
  simp only[zg,q5,↓reduceDIte,qS,qH,List.map_cons,List.map_nil,Cr,List.sum_nil,add_zero] at a0 U Z
  let d₀:Fn (17*M+6)×Bool:=(zh M j.1 14 j.2 (by omega),false)
  let d₁:Fn (17*M+6)×Bool:=(zh M j.1 15 j.2 (by omega),false)
  let d₂:Fn (17*M+6)×Bool:=(zh M j.1 16 j.2 (by omega),false)
  have O:zp M o (jh M j.1 j.2)=[d₀,d₁,d₂]:=by
    have Y:((jh M j.1 j.2).1-(4*M+4))/4=j.1:=by dsimp only[jh];omega
    have X:((jh M j.1 j.2).1-(4*M+4))%4=3:=by dsimp only[jh];omega
    dsimp only[zp]
    rw[Ec (by dsimp[jh];omega),Ec (by dsimp[jh];omega),
      Ea (by dsimp[jh];omega),Ec (by dsimp[jh];omega)]
    simp only[Y,X];rfl
  have S:=zc.toDisk_rot_getElem (jS M o) (jh M j.1 j.2)
  have hlink:K.IsInteriorTrivalentLink (jh M j.1 j.2) d₀ d₁ d₂:={
     degree_three:=by
      rw[show K.vertexDegree (jh M j.1 j.2)=(zp M o (jh M j.1 j.2)).length from
       zc.qvd1 (jS M o) (jh M j.1 j.2),O];rfl
     src₀:=by simp[K,sLd,zc.qtd,jS,d₀,zi,zu,zh,Jz j.1 14 j.2]
     rot₀:=by
      have qk:∀ l:Ls (Fn (17*M+6)×Bool),
       (∀ i (hi:i<l.length),K.rot (l[i]'hi)=l[(i+1)%l.length]'(An _ (Ei (A2 _) hi)))->
       l=[d₀,d₁,d₂]->K.rot d₀=d₁:=by rintro _ H rfl;exact H 0 (by simp)
      exact qk _ S O
     rot₁:=by
      have qk:∀ l:Ls (Fn (17*M+6)×Bool),
       (∀ i (hi:i<l.length),K.rot (l[i]'hi)=l[(i+1)%l.length]'(An _ (Ei (A2 _) hi)))->
       l=[d₀,d₁,d₂]->K.rot d₁=d₂:=by rintro _ H rfl;exact H 1 (by simp)
      exact qk _ S O
     rot₂:=by
      have qk:∀ l:Ls (Fn (17*M+6)×Bool),
       (∀ i (hi:i<l.length),K.rot (l[i]'hi)=l[(i+1)%l.length]'(An _ (Ei (A2 _) hi)))->
       l=[d₀,d₁,d₂]->K.rot d₂=d₀:=by rintro _ H rfl;simpa using H 2 (by simp)
      exact qk _ S O
     edges_ne₀₁:=by simp[d₀,d₁,zh,Fin.ext_iff]
     edges_ne₁₂:=by simp[d₁,d₂,zh,Fin.ext_iff]
     edges_ne₂₀:=by simp[d₂,d₀,zh,Fin.ext_iff]
     bounded_distinct:=⟨qs M j.1 6 j.2 (by omega),qs M j.1 7 j.2 (by omega),
       qs M j.1 8 j.2 (by omega),by simp[qs,Fin.ext_iff],by simp[qs,Fin.ext_iff],
       by simp[qs,Fin.ext_iff],
       by simp[K,sLd,zc.qtd,jS,d₀,zP,zh,Jz j.1 14 j.2],
       by simp[K,sLd,zc.qtd,jS,d₁,zP,zh,Jz j.1 15 j.2],
       by simp[K,sLd,zc.qtd,jS,d₂,zP,zh,Jz j.1 16 j.2]⟩}
  obtain⟨⟨_,hlb⟩,_⟩:=pTvB R hlink
  have hgt:L<3*min (R.edgeLen d₀.1) (min (R.edgeLen d₁.1) (R.edgeLen d₂.1)):=by
    have a3:=R.edgeLen_pos (zh M j.1 11 j.2 (by omega))
    have a4:=R.edgeLen_pos (zh M j.1 12 j.2 (by omega))
    have a5:=R.edgeLen_pos (zh M j.1 13 j.2 (by omega));dsimp only[C] at B;dsimp only[d₀,d₁,d₂]
    omega
  dsimp only[trivalentMinRelatorLength] at hlb
  split_ifs at hlb<;>omega
 exact⟨rfl,rfl,rfl,Yg,YQ,⟨W,rfl⟩,Uh⟩
private def qA {α : Type} [Fintype α] [DecidableEq α] (σ : ep α) (x : α) :ℕ:=
 (Finset.univ.filter (fun y : α =>∃ k<Fintype.card α,(σ ^ k) x=y)).card
private def zX {α : Type} [Fintype α] [DecidableEq α] (σ : ep α) (x : α) : Ls α :=
 List.ofFn (fun i:Fn (qA σ x)=>(σ ^ i.1) x)
private lemma z6 {α : Type} [Fintype α] [DecidableEq α] (σ : ep α) (x : α) :
 let n:=qA σ x;let L:=zX σ x
 0<n∧L.length=n∧L.Nodup∧(σ ^ n) x=x∧(∀ y : α,y∈L↔Equiv.Perm.SameCycle σ x y)∧(∀(i:ℕ) (hi:i<n),
   σ (L[i]'(by dsimp only[L,zX];rw[B4];exact hi))=L[(i+1)%n]'(by
      dsimp only[L,zX];rw[B4]
      exact An _ (by omega))):=by
 set S:=Finset.univ.filter (fun y : α =>∃ k<Fintype.card α,(σ ^ k) x=y);set n:=S.card
 have Q:0<n:=Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨Ay _,0,Fintype.card_pos_iff.mpr ⟨x⟩,rfl⟩⟩
 have Y:∃ m:ℕ,0<m∧(σ ^ m) x=x:=by
  let f:Fn (Fintype.card α +1)-> α :=fun i=>(σ ^ i.1) x
  obtain⟨a,b,W5,qr⟩:∃ a b,a≠b∧f a=f b:=by
   by_contra hno;have Ra:Ab f:=fun a b h=>Decidable.byContradiction (fun jo=>hno ⟨a,b,jo,h⟩)
   have:=Fintype.card_le_of_injective f Ra
   simp at this
  wlog jW:a.1<b.1 generalizing a b
  · exact this b a W5.symm qr.symm (by have:=Fin.val_ne_of_ne W5;omega)
  refine⟨b.1-a.1,by omega,(σ ^ a.1).injective ?_⟩
  rw[←Equiv.Perm.mul_apply,←pow_add,show a.1+(b.1-a.1)=b.1 by omega];exact qr.symm
 have Kv:∃ p:ℕ,0<p∧(σ ^ p) x=x∧∀ q:ℕ,0<q->q<p->(σ ^ q) x≠x:=by
  obtain⟨m,hm,G1⟩:=Y
  have GY:∀ M:ℕ,(∃ k,0<k∧k≤M∧(σ ^ k) x=x)->∃ p,0<p∧(σ ^ p) x=x∧∀ q,0<q->q<p->(σ ^ q) x≠x:=by
   intro M;induction M with
   | zero=>rintro⟨k,hk,WG,_⟩;omega
   | succ M ih=>
    intro Kn
    by_cases jO:∃ k,0<k∧k≤M∧(σ ^ k) x=x
    · exact ih jO
    · rcases Kn with⟨k,hk,P,G⟩
      have O:k=M+1:=by by_contra jo;exact jO ⟨k,hk,by omega,G⟩
      subst O;exact⟨M+1,hk,G,fun q bR Z J=>jO ⟨q,bR,by omega,J⟩⟩
  exact GY m ⟨m,hm,Ej m,G1⟩
 obtain⟨p,l,B,o⟩:=Kv
 have H:∀ k:ℕ,(σ ^ k) x=(σ ^ (k%p)) x:=by
  intro k
  have Vq:∀ t:ℕ,(σ ^ (p*t)) x=x:=by
   intro t;induction t with
   | zero=>simp
   | succ t ih=>rw[Nat.mul_succ,pow_add,Equiv.Perm.mul_apply,B,ih]
  conv_lhs=>rw[←Nat.mod_add_div k p,pow_add,Equiv.Perm.mul_apply,Vq]
 have I:Ab (fun i:Fn p=>(σ ^ i.1) x):=by
  intro a b qr;rcases lt_trichotomy a.1 b.1 with jW|h0|hgt
  · exfalso;apply o (b.1-a.1) (by omega) (by omega)
    apply(σ ^ a.1).injective
    rw[←Equiv.Perm.mul_apply,←pow_add,show a.1+(b.1-a.1)=b.1 by omega];exact qr.symm
  · exact fx h0
  · exfalso;apply o (a.1-b.1) (by omega) (by omega)
    apply(σ ^ b.1).injective
    rw[←Equiv.Perm.mul_apply,←pow_add,show b.1+(a.1-b.1)=a.1 by omega];exact qr
 have T:S=Finset.univ.image (fun i:Fn p=>(σ ^ i.1) x):=by
  ext y;simp only[S,Ax,Ay,true_and,Finset.mem_image];constructor
  · rintro⟨k,_,rfl⟩;exact⟨⟨k%p,An k l⟩,(H k).symm⟩
  · rintro⟨i,rfl⟩;have U:p≤Fintype.card α :=by simpa using Fintype.card_le_of_injective _ I
    exact⟨i.1,Bt i.2 U,rfl⟩
 have C:n=p:=by change S.card=p;rw[T,Bc _ I,Finset.card_fin]
 have X:∀ y : α,Equiv.Perm.SameCycle σ x y↔∃ i:Fn n,(σ ^ i.1) x=y:=by
  intro y;constructor
  · rintro⟨z,rfl⟩
    cases z with
    | ofNat k=>
     rw[Int.ofNat_eq_natCast,H0,H];exact⟨⟨k%p,C.symm▸An k l⟩,rfl⟩
    | negSucc k=>
     let r:=(p-(k+1)%p)%p
     have QO:((k+1)+r)%p=0:=by
      have jW:(k+1)%p<p:=An _ l
      by_cases hz:(k+1)%p=0
      · rw[Cc,hz];dsimp only[r];rw[hz,Nat.sub_zero,A3];simp
      · have qk:p-(k+1)%p<p:=by omega
        have hr:r=p-(k+1)%p:=Ao qk;rw[Cc,hr,Ao qk,show(k+1)%p+(p-(k+1)%p)=p by omega,A3]
     refine⟨⟨r,C.symm▸An _ l⟩,?_⟩;apply(σ ^ (k+1)).injective
     rw[←Equiv.Perm.mul_apply,←pow_add,H,QO,pow_zero,Equiv.Perm.one_apply,zpow_negSucc]
     rw[←Equiv.Perm.mul_apply,mul_inv_cancel,Equiv.Perm.one_apply]
  · rintro⟨i,rfl⟩;exact⟨i.1,by rw[H0]⟩
 refine⟨Q,by simp[zX],?_,by change(σ ^ n) x=x;rwa[C],?_,?_⟩
 · rw[E6]
   intro⟨a,ha⟩ ⟨b,hb⟩ qr
   simp only[zX,B4] at ha hb;have h:(⟨a,C▸ha⟩:Fn p)=⟨b,C▸hb⟩:=I (by simpa[zX] using qr)
   exact fx (Fin.mk.inj h)
 · intro y;simp only[zX,List.mem_ofFn,X];exact⟨fun⟨i,h⟩=>⟨i,h⟩,fun⟨i,h⟩=>⟨i,h⟩⟩
 · intro i hi;dsimp only[zX];simp only[B1];rw[←Equiv.Perm.mul_apply,←pow_succ',H (i+1)]
   exact cA (fun m=>(σ ^ ((i+1)%m)) x) C.symm
private def qg (L : Ls (FL 2)) :Prop:= ∀(i:ℕ) (h₁:i<L.length) (h₂:i+1<L.length),
  L[i+1]'h₂≠freeLiteralInv (L[i]'h₁)
private lemma qq {A B : Ls (FL 2)} (hA : qg A) (hB : qg B)
 (l : ∀ (ha : 0 < A.length) (hb : 0 < B.length),
  B[0]'hb ≠ freeLiteralInv (A[A.length - 1]'(by omega))) :
 qg (A++B):=by
 intro i h₁ h₂;rw[Ev] at h₁ h₂
 by_cases WI:i+1<A.length
 · rw[A4 WI,A4 (by omega)];exact hA i (by omega) WI
 · by_cases Vy:i<A.length
   · have VO:i=A.length-1:=by omega
     rw[A5 (by omega),
     A4 Vy]
     have h0:i+1-A.length=0:=by omega
     have jo:=l (by omega) (by omega)
     have hl:B[i+1-A.length]'(by omega)=B[0]'(by omega):=by simp[h0]
     have hr:A[i]'Vy=A[A.length-1]'(by omega):=by simp[VO]
     rw[hl,hr];exact jo
   · rw[A5 (by omega),A5 (by omega)];have qk:i+1-A.length=(i-A.length)+1:=by omega
     simpa[qk] using hB (i-A.length) (by omega) (by omega)
private def Yw (W : Ls (FL 2)) :Ls (FL 2):=
 if h:0<W.length then if W[W.length-1]'(by omega)=qZ then W++[qf,qp] else W++[qp]
 else [qp]
private lemma Zv {W : Ls (FL 2)} (hW : qg W) :
 let B:=Yw W
 0<B.length∧W.length<B.length∧qg B∧(∀(hb:0<B.length),B[B.length-1]'(by omega)=qp)∧
  (∀(i:ℕ) (hi:i<W.length),B[i]'(by
    dsimp only[B,Yw];split_ifs<;>simp<;>omega)=W[i]'hi):=by
 dsimp only[Yw]
 split_ifs with h0 q2
 · refine⟨by simp,by simp,qq hW ?_ ?_,fun _=>by simp,fun i hi=>A4 hi⟩
   · intro i h1 h2;rcases i with _|i
     · simp[qf,freeLiteralInv]
     · simp at h2
   · intro _ _;rw[q2];simp[qf,freeLiteralInv]
 · refine⟨by simp,by simp,qq hW (fun _ _ h2=>by simp at h2) ?_,fun _=>by simp,fun i hi=>A4 hi⟩
   intro _ _ qr;apply q2
   have h1:=cA freeLiteralInv qr;rw[zf] at h1;exact h1.symm
 · refine⟨Er,show W.length<1 by omega,fun _ _ h2=>by simp at h2,fun _=>by simp,fun _ hi=>by omega⟩
private def qy (U B : Ls (FL 2)) :Ls (FL 2)×ℕ:=
 if B.head? =some qZ then((U++[qf])++B,U.length+1)
 else(U++B,U.length)
private lemma Q9 {U B : Ls (FL 2)}
 (hU0 : 0 < U.length) (hUR : qg U) (hUA : U[U.length - 1]'(by omega) = qp)
 (C : 0 < B.length) (l : qg B) (o : B[B.length - 1]'(by omega) = qp) :
 U.length≤(qy U B).2∧(qy U B).2+B.length=(qy U B).1.length∧qg (qy U B).1∧
   (∀(i:ℕ) (hi:i<U.length),(qy U B).1[i]'(by
    dsimp only[qy];split_ifs<;>simp<;>omega)=U[i]'hi)∧
   (∀(j:ℕ) (hj:j<B.length),(qy U B).1[(qy U B).2+j]'(by
    dsimp only[qy];split_ifs<;>simp<;>omega)=B[j]'hj)∧
   (∀(hp:0<(qy U B).1.length),(qy U B).1[(qy U B).1.length-1]'(by omega)=qp):=by
 have G:B.head? =some (B[0]'C):=by cases B with|nil=>simp at C | cons _ _=>rfl
 by_cases hh:B.head? =some qZ
 · simp only[qy,hh,↓reduceIte];have q:B[0]'C=qZ:=Au (G.symm.trans hh)
   have r:qg (U++[qf]):=qq hUR (fun _ _ h2=>by simp at h2)
     (fun _ _=>by rw[hUA];simp[qf,freeLiteralInv])
   have H:qg ((U++[qf])++B):=qq r l (fun _ _=>by rw[q];simp[qZ,qf,freeLiteralInv])
   refine⟨by omega,by simp;omega,H,fun i hi=>by
     have h1:i<(U++[qf]).length:=by simp;omega
     exact(A4 h1).trans (A4 hi),
    fun j hj=>by
     have z9:(U++[qf]).length=U.length+1:=by simp
     rw[A5 (by omega)];simp,
    fun _=>by
     rw[A5 (by simp;omega)]
     convert o using 2;simp;omega⟩
 · simp only[qy,hh,↓reduceIte];have q:B[0]'C≠qZ:=fun h=>hh (G.trans (cA some h))
   have r:qg (U++B):=qq hUR l (fun _ _ qr=>q (by rw[qr,hUA];rfl))
   refine⟨Ej _,by simp,r,fun i hi=>A4 hi,fun j hj=>by rw[A5 (by omega)];simp,fun _=>by
      rw[A5 (by rw[Ev];omega)]
      convert o using 2;simp;omega⟩
private lemma yM (K : Ah) (hArc : K.HasSingleInternalArcFaces) : ∀ f:Fn K.numFaces,
  ∃(B:Fn K.numEdges×Bool) (k:ℕ),let L:=zX K.faceNext B
   K.leftFace B=some f∧k<L.length∧(∀(i:ℕ) (hi:i<L.length),K.IsInternalDart (L[i]'hi)↔i<k):=by
 intro f
 have UB:∀ d,Decidable (K.IsInternalDart d):=fun d=>
  match h1:K.leftFace d,h2:K.leftFace (dartRev K.numEdges d) with
  | some f,some g=>isTrue ⟨⟨f,h1⟩,⟨g,h2⟩⟩
  | none,_=>isFalse (fun⟨⟨_,h⟩,_⟩=>by rw[h1] at h;cases h)
  | _,none=>isFalse (fun⟨_,⟨_,h⟩⟩=>by rw[h2] at h;cases h)
 obtain⟨⟨dout,l,r⟩,huniq⟩:=hArc f
 have I:∀ G d,K.leftFace G=some f->(d∈zX K.faceNext G↔K.leftFace d=some f):=by
  intro G d Y1;rw[(z6 K.faceNext G).2.2.2.2.1];constructor
  · rintro⟨z,rfl⟩
    have JJ:∀ m,K.leftFace ((K.faceNext ^ m) G)=some f:=by
     intro m;induction m with
     | zero=>exact Y1
     | succ m ih=>
      rw[pow_succ',Equiv.Perm.mul_apply];exact(K.leftFace_faceNext _).trans ih
    cases z with
    | ofNat m=>rw[Int.ofNat_eq_natCast,H0];exact JJ m
    | negSucc m=>
     have X0:∀ t x,K.leftFace ((K.faceNext.symm ^ t) x)=K.leftFace x:=by
      intro t;induction t with
      | zero=>intro _;rfl
      | succ t ih=>
       intro x;rw[pow_succ',Equiv.Perm.mul_apply]
       have h:=K.leftFace_faceNext (K.faceNext.symm ((K.faceNext.symm ^ t) x))
       change K.leftFace (K.faceNext (K.faceNext.symm _))=_ at h
       rw[Af] at h;exact h.symm.trans (ih x)
     rw[zpow_negSucc];exact(X0 (m+1) G).trans Y1
  · intro hd;exact K.leftFace_sameCycle G d (Y1.trans hd.symm)
 by_cases U:∃ d,K.leftFace d=some f∧¬K.IsInternalDart d∧K.IsInternalDart (K.faceNext d)
 · obtain⟨dt,q,o,C⟩:=U;let B:=K.faceNext dt
   have H:K.leftFace B=some f:=(K.leftFace_faceNext dt).trans q;set L:=zX K.faceNext B
   have Yz:=z6 K.faceNext B;have bZ:dt∈L:=(I B dt H).mpr q;have Sq:L.length=qA K.faceNext B:=Yz.2.1
   have T:0<L.length:=by rw[Sq];exact Yz.1
   have X:L[L.length-1]'(Cf T Er)=dt:=by
    have Qe:=Yz.2.2.2.2.2 (L.length-1) (by omega)
    have JF:(L.length-1+1)%qA K.faceNext B=0:=by rw[show L.length-1+1=qA K.faceNext B by omega,A3]
    have d0:L[0]'T=B:=by simp[L,zX]
    apply K.faceNext.injective
    exact Qe.trans (by simp only[JF];exact d0)
   have Kd:∃ i,∃ hi:i<L.length,¬K.IsInternalDart (L[i]'hi):=⟨L.length-1,Cf T Er,X.symm▸o⟩
   have Z:∃ k,∃ hk:k<L.length,¬K.IsInternalDart (L[k]'hk)∧
    ∀ j (hj:j<k),K.IsInternalDart (L[j]'(Nat.lt_trans hj hk)):=by
    rcases Kd with⟨m,hm,O⟩
    induction m using Nat.strong_induction_on with
    | h m ih=>
     by_cases jO:∃ j,∃ hj:j<m,¬K.IsInternalDart (L[j]'(Nat.lt_trans hj hm))
     · obtain⟨j,hj,S⟩:=jO;exact ih j hj (Nat.lt_trans hj hm) S
     · exact⟨m,hm,O,fun j hj=>@Decidable.byContradiction _ (UB _) (fun hn=>jO ⟨j,hj,hn⟩)⟩
   obtain⟨k,hk,Q,J⟩:=Z
   have Vd:∀ i (hi:i<L.length),k≤ i->¬K.IsInternalDart (L[i]'hi):=by
    intro i hi a9;obtain⟨d,rfl⟩:∃ d,i=k+d:=⟨i-k,by omega⟩
    induction d with
    | zero=>exact Q
    | succ d ih=>
     have Vc:=ih (by omega) (by omega);intro Vg
     have jb:K.faceNext (L[k+d]'(by omega))=L[k+d+1]'hi:=by
       have hs:=Yz.2.2.2.2.2 (k+d) (by omega);have JF:(k+d+1)%qA K.faceNext B=k+d+1:=Ao (by omega)
       simpa only[JF] using hs
     have Re:K.leftFace (L[k+d]'(by omega))=some f:=(I B _ H).mp (List.getElem_mem _)
     have GW:L[k+d]'(by omega)=dt:=huniq _ dt Re q Vc (jb.symm▸Vg) o C
     have dc:k+d=L.length-1:=(List.Nodup.getElem_inj_iff Yz.2.2.1).mp (GW.trans X.symm);omega
   refine⟨B,k,H,hk,fun i hi=> ?_⟩
   by_cases Y:i<k
   · exact⟨fun _=>Y,fun _=>J i Y⟩
   · exact⟨fun Vg=>Ez Vg (Vd i hi (by omega)),fun h=>by omega⟩
 · let L:=zX K.faceNext dout;have Yz:=z6 K.faceNext dout
   have Ud:∀ i (hi:i<L.length),¬K.IsInternalDart (L[i]'hi):=by
    intro i;induction i with
    | zero=>intro hi;simpa[L,zX] using r
    | succ i ih=>
     intro hi Vg;have P:=ih (Nat.lt_of_succ_lt hi)
     have Qe:=Yz.2.2.2.2.2 i (Yz.2.1▸Nat.lt_of_succ_lt hi)
     have JF:(i+1)%qA K.faceNext dout=i+1:=Ao (by rw[←Yz.2.1];exact hi)
     have fB:K.faceNext (L[i]'(Nat.lt_of_succ_lt hi))=L[i+1]'hi:=Qe.trans (by simp only[JF];rfl)
     exact U ⟨L[i]'(Nat.lt_of_succ_lt hi),(I dout _ l).mp (List.getElem_mem _),P,fB.symm▸Vg⟩
   exact⟨dout,0,l,Yz.2.1▸Yz.1,fun i hi=>⟨fun Vg=>Ez Vg (Ud i hi),fun h=>by omega⟩⟩
private lemma pSiA (K : Ah) (hW : K.IsWeinbaumDiskShape) (hArc : K.HasSingleInternalArcFaces) :
 K.IsTwoGenPrimitiveRealizable:=by
 let Z:Fn K.numVertices->Fn K.numEdges×Bool:=fun v=>D9 (K.src_surj v)
 have V9:∀ v,K.src (Z v)=v:=fun v=>Ep (K.src_surj v)
 let G:Fn K.numVertices->Ls (Fn K.numEdges×Bool):=fun v=>zX K.rot (Z v)
 have ZL:∀ v d,d∈G v↔K.src d=v:=by
  intro v d;rw[(z6 K.rot (Z v)).2.2.2.2.1];constructor
  · rintro⟨z,rfl⟩
    have JJ:∀ k:ℕ,K.src ((K.rot ^ k) (Z v))=v:=by
     intro k;induction k with
     | zero=>exact V9 v
     | succ k ih=>rw[pow_succ',Equiv.Perm.mul_apply,K.rot_src,ih]
    cases z with
    | ofNat k=>rw[Int.ofNat_eq_natCast,H0];exact JJ k
    | negSucc k=>
     have X0:∀ m d₀,K.src ((K.rot.symm ^ m) d₀)=K.src d₀:=by
      intro m;induction m with
      | zero=>intro _;rfl
      | succ m ih=>
       intro d₀;rw[pow_succ',Equiv.Perm.mul_apply]
       have h:=K.rot_src (K.rot.symm ((K.rot.symm ^ m) d₀));rw[Af] at h;exact h.symm.trans (ih d₀)
     rw[zpow_negSucc];exact(X0 (k+1) (Z v)).trans (V9 v)
  · intro hs;exact K.rot_sameCycle (Z v) d ((V9 v).trans hs.symm)
 have Vk:∀ v,(G v).length=K.vertexDegree v:=by
  intro v;have Zy:=(z6 K.rot (Z v)).2.2.1
  have Ws:(G v).toFinset=Finset.univ.filter (fun d=>K.src d=v):=by ext d;simp[ZL v d]
  rw[←List.toFinset_card_of_nodup Zy,Ws];rfl
 let O:Fn K.numEdges×Bool->FL 2:=fun d=>let L:=G (K.src d)
  let QN:=L.idxOf d
  if QN+1=L.length then qf
  else if QN%2=0 then qp else qZ
 have W7:∀ d:Fn K.numEdges×Bool,2≤K.vertexDegree (K.src d)->O (K.rot d)≠O d:=by
  intro d J4;set v:=K.src d;have Yz:=z6 K.rot (Z v);have z9:(G v).length=K.vertexDegree v:=Vk v
  have Qm:d∈G v:=(ZL v d).mpr rfl;set i:=(G v).idxOf d
  have hi:i<(G v).length:=List.idxOf_lt_length_of_mem Qm
  have jR:(G v)[i]'hi=d:=List.getElem_idxOf hi
  have jb:K.rot d=(G v)[(i+1)%(G v).length]'(An _ (by omega)):=by
    have hs:=Yz.2.2.2.2.2 i (by rw[←Yz.2.1];exact hi)
    have hl:K.rot ((G v)[i]'hi)=K.rot d:=cA K.rot jR
    exact hl.symm.trans (hs.trans (by
      have qr:(i+1)%qA K.rot (Z v)=(i+1)%(G v).length:=by rw[Yz.2.1]
      simp only[qr];rfl))
  have V5:(G v).idxOf (K.rot d)=(i+1)%(G v).length:=by
    rw[jb];exact Yz.2.2.1.idxOf_getElem ((i+1)%(G v).length) (An _ (by omega))
  have Up:K.src (K.rot d)=v:=K.rot_src d;dsimp only[O];simp only[Up,V5]
  change(if(i+1)%(G v).length+1=(G v).length then qf else if(i+1)%(G v).length%2=0 then qp else qZ)≠
    (if i+1=(G v).length then qf else if i%2=0 then qp else qZ)
  by_cases q2:i+1=(G v).length
  · rw[q2,A3,Eb rfl,Ea (by omega),Eb rfl];simp[qp,qf]
  · have hm:(i+1)%(G v).length=i+1:=Ao (by omega);rw[hm,Ea q2]
    split_ifs<;>first|omega|simp[qp,qZ,qf]
 let QE:FL 2->FL 2->FL 2:=fun a b=>if qp≠a∧qp≠b then qp else if qZ≠a∧qZ≠b then qZ
  else if qf≠a∧qf≠b then qf
  else yL
 have UW:∀ a b:FL 2,QE a b≠a∧QE a b≠b:=by
  intro a b;dsimp only[QE]
  split_ifs with h1 h2 h3
  · exact h1
  · exact h2
  · exact h3
  · have h4:∀ z:FL 2,z=qp∨z=qZ∨z=qf∨z=yL:=by
     rintro⟨⟨k,hk⟩,_|_⟩<;>(rcases k with _|_|k<;>first|omega|simp[qp,qZ,qf,yL])
    rcases h4 a with rfl|rfl|rfl|rfl<;>rcases h4 b with rfl|rfl|rfl|rfl<;>
     simp[qp,qZ,qf,yL] at h1 h2 h3 ⊢
 let T:Fn K.numEdges×Bool->Ls (FL 2):=fun d=>let x:=O (d.1,false)
  let y:=freeLiteralInv (O (d.1,true));let m:=QE (freeLiteralInv x) (freeLiteralInv y)
  if d.2 then [freeLiteralInv y,freeLiteralInv m,freeLiteralInv x] else [x,m,y]
 have yg:∀ d:Fn K.numEdges×Bool,(T d).length=3∧qg (T d)∧
  (T d)[0]'(by dsimp only[T];cases d.2<;>simp)=O d∧
  (T d)[2]'(by dsimp only[T];cases d.2<;>simp)=freeLiteralInv (O (dartRev K.numEdges d)):=by
  intro⟨e,b⟩
  set x:=O (e,false);set y:=freeLiteralInv (O (e,true))
  obtain⟨yO,VC⟩:=UW (freeLiteralInv x) (freeLiteralInv y)
  have S3:∀ u v w:FL 2,v≠freeLiteralInv u->w≠freeLiteralInv v->qg [u,v,w]:=by
   intro u v w h1 h2 i _ WI;rcases i with _|_|i
   · exact h1
   · exact h2
   · simp at WI;omega
  have Ks:∀ u v:FL 2,u≠freeLiteralInv v->v≠freeLiteralInv u:=fun u v KF h=>KF (by rw[h,zf])
  have SQ:∀ u v:FL 2,u≠v->freeLiteralInv u≠freeLiteralInv v:=fun u v KF h=>KF (by
    rw[←zf u,←zf v,h])
  cases b
  · exact⟨rfl,S3 _ _ _ yO (Ks _ _ VC),rfl,rfl⟩
  · exact⟨rfl,S3 _ _ _ (fun h=>VC (by
     have h1:=cA freeLiteralInv h
     rwa[zf (QE _ _),zf (freeLiteralInv y)] at h1))
     (fun h=>yO (by rw[zf] at h;exact h.symm)),
     zf _,rfl⟩
 have Ur:∀(e:Fn K.numEdges) (t:ℕ) (ht:t<3),(T (e,true))[t]'(by rw[(yg _).1];exact ht)=
    freeLiteralInv ((T (e,false))[2-t]'(by rw[(yg _).1];omega)):=by
  intro e t ht;rcases t with _|_|_|t<;>first|omega|simp[T]
 obtain⟨dt,q,a5⟩:∃ dt:Fn K.numEdges×Bool->Ls (FL 2),(∀ d:Fn K.numEdges×Bool,
   (dt d).length=3∧qg (dt d)∧
   (∀ h0:0<(dt d).length,(dt d)[0]'h0=O d)∧
   (∀ h2:2<(dt d).length,(dt d)[2]'h2=freeLiteralInv (O (dartRev K.numEdges d))))∧
  (∀(e:Fn K.numEdges) (t:ℕ) (ht:t<3),
   (∀ h1 h2,(dt (e,true))[t]'h1=freeLiteralInv ((dt (e,false))[2-t]'h2))):=
  ⟨T,fun d=>⟨(yg d).1,(yg d).2.1,fun _=>(yg d).2.2.1,fun _=>(yg d).2.2.2⟩,fun e t ht _ _=>Ur e t ht⟩
 have Yt:∀ d:Fn K.numEdges×Bool,K.IsInternalDart d->2≤K.vertexDegree (K.src d):=by
  intro d Q8
  have ju:0<K.vertexDegree (K.src d):=Finset.card_pos.mpr ⟨d,Finset.mem_filter.mpr ⟨Ay d,rfl⟩⟩
  by_contra jW;have h1:K.vertexDegree (K.src d)=1:=by omega
  obtain⟨d',dl,a4⟩:=hW.no_internal_valence_one (K.src d) h1;obtain⟨dd,a9⟩:=Finset.card_eq_one.mp h1
  have UR:d=dd:=Finset.mem_singleton.mp (a9▸Finset.mem_filter.mpr ⟨Ay d,rfl⟩)
  have G8:d'=dd:=Finset.mem_singleton.mp (a9▸Finset.mem_filter.mpr ⟨Ay d',dl⟩)
  rcases Q8.1 with⟨f,hf⟩
  rw[UR,←G8,a4] at hf;cases hf
 have Q1:=yM K hArc;let I:Fn K.numFaces->Fn K.numEdges×Bool:=fun f=>D9 (Q1 f)
 let B:Fn K.numFaces->ℕ:=fun f=>D9 (Ep (Q1 f))
 let o:Fn K.numFaces->Ls (Fn K.numEdges×Bool):=fun f=>zX K.faceNext (I f)
 have S:∀ f:Fn K.numFaces,K.leftFace (I f)=some f∧B f<(o f).length∧(∀(i:ℕ) (hi:i<(o f).length),
   K.IsInternalDart ((o f)[i]'hi)↔i<B f):=
  fun f=>Ep (Ep (Q1 f))
 have yk:∀ f d,d∈o f↔K.leftFace d=some f:=by
  intro f d;have Y1:=(S f).1;rw[(z6 K.faceNext (I f)).2.2.2.2.1];constructor
  · rintro⟨z,rfl⟩
    have JJ:∀ m,K.leftFace ((K.faceNext ^ m) (I f))=some f:=by
     intro m;induction m with
     | zero=>exact Y1
     | succ m ih=>rw[pow_succ',Equiv.Perm.mul_apply];exact(K.leftFace_faceNext _).trans ih
    cases z with
    | ofNat m=>rw[Int.ofNat_eq_natCast,H0];exact JJ m
    | negSucc m=>
     have X0:∀ t x,K.leftFace ((K.faceNext.symm ^ t) x)=K.leftFace x:=by
      intro t;induction t with
      | zero=>intro _;rfl
      | succ t ih=>
       intro x;rw[pow_succ',Equiv.Perm.mul_apply]
       have h:=K.leftFace_faceNext (K.faceNext.symm ((K.faceNext.symm ^ t) x))
       change K.leftFace (K.faceNext (K.faceNext.symm _))=_ at h
       rw[Af] at h;exact h.symm.trans (ih x)
     rw[zpow_negSucc];exact(X0 (m+1) (I f)).trans Y1
  · intro hd;exact K.leftFace_sameCycle (I f) d (Y1.trans hd.symm)
 let Q:Fn K.numFaces->Ls (FL 2):=fun f=>List.ofFn (fun s:Fn (3*B f)=>let QN:=s.1/3
   have Jt:QN<(o f).length:=by have:=(S f).2.1;omega
   (dt ((o f)[QN]'Jt))[s.1%3]'(by rw[(q _).1];omega))
 have WC:∀ f:Fn K.numFaces,qg (Q f):=by
  intro f i h1 h2;simp only[Q,B4] at h1 h2;simp only[Q,B1];have Yz:=z6 K.faceNext (I f)
  have i6:=(S f).2.1
  by_cases Sl:(i+1)/3=i/3
  · have Ze:(i+1)%3=i%3+1:=by omega
    have Jt:i/3<(o f).length:=by omega
    have hq:∀(a b r1 r2:ℕ) (ha:a<(o f).length) (hb:b<(o f).length) (Xx:r1<(dt ((o f)[a]'ha)).length)
     (X5:r2<(dt ((o f)[b]'hb)).length),
     b=a->r2=r1+1->
     (dt ((o f)[b]'hb))[r2]'X5≠freeLiteralInv ((dt ((o f)[a]'ha))[r1]'Xx):=by
     intro a _ r1 _ ha _ Xx X5 rfl rfl;exact(q _).2.1 r1 Xx X5
    exact hq (i/3) ((i+1)/3) (i%3) ((i+1)%3) Jt _ _ _ Sl Ze
  · set QN:=i/3;have ZW:(i+1)/3=QN+1:=by omega
    have Wd:(i+1)%3=0:=by omega
    have X5:i%3=2:=by omega
    set UK:=(o f)[QN]'(by omega);set ZG:=(o f)[QN+1]'(by omega)
    have Ys:K.faceNext UK=ZG:=by
      have fz:(o f).length=qA K.faceNext (I f):=Yz.2.1;have hs:=Yz.2.2.2.2.2 QN (by omega)
      have JF:(QN+1)%qA K.faceNext (I f)=QN+1:=Ao (by omega);exact hs.trans (by simp only[JF];rfl)
    have V4:K.rot ZG=dartRev K.numEdges UK:=by rw[←Ys];exact Af K.rot _
    have UV:K.IsInternalDart ZG:=((S f).2.2 (QN+1) (by omega)).mpr (by omega)
    have jo:=W7 ZG (Yt ZG UV);rw[V4] at jo;simp only[ZW,Wd,X5];rw[(q ZG).2.2.1 _,(q UK).2.2.2 _,zf]
    exact jo.symm
 let Go:Fn K.numFaces->Ls (FL 2):=fun f=>Yw (Q f)
 have R9:∀ m (hm:m≤K.numFaces),∃(U:Ls (FL 2)) (l:ℕ->ℕ),0<U.length∧qg U∧
   (∀(hu:0<U.length),U[U.length-1]'(by omega)=qp)∧
   (∀ a (ha:a<m),∃ jW:l a+3*B ⟨a,by omega⟩<U.length,∀ s (hs:s<3*B ⟨a,by omega⟩),
      U[l a+s]'(Nat.lt_trans (Nat.add_lt_add_left hs _) jW)=(Q ⟨a,by omega⟩)[s]'(by simp[Q,hs]))∧
   (∀ a b (ha:a<m) (hb:b<m),a<b->l a+3*B ⟨a,by omega⟩<l b):=by
  intro m;induction m with
  | zero=>
   intro _;exact⟨[qp],fun _=>0,by simp,fun _ _ h2=>by simp at h2,
    fun _=>rfl,fun _ h=>by omega,fun _ _ h=>by omega⟩
  | succ m ih=>
   intro hm;obtain⟨U,l,hU0,hUR,hUA,C,H⟩:=ih (Nat.le_of_succ_le hm);let fm:Fn K.numFaces:=⟨m,hm⟩
   have Gc:=Zv (WC fm);have Qc:=Q9 hU0 hUR (hUA hU0) Gc.1 Gc.2.2.1 (Gc.2.2.2.1 Gc.1)
   let P:=qy U (Go fm);have c8:U.length≤P.2:=Qc.1;have f1:P.2+(Go fm).length=P.1.length:=Qc.2.1
   let X8:ℕ->ℕ:=fun a=>if a=m then P.2 else l a;have WO:(Q fm).length=3*B fm:=by simp[Q]
   have Rm:0<P.1.length:=Bt Gc.1 (by rw[←f1];exact C0 _ _)
   refine⟨P.1,X8,Rm,Qc.2.2.1,Qc.2.2.2.2.2,?_,?_⟩
   · intro a ha
     by_cases Ga:a=m
     · subst a;have KI:P.2+3*B fm<P.1.length:=by rw[←f1,←WO];exact Nat.add_lt_add_left Gc.2.1 _
       refine⟨by simpa only[X8,↓reduceIte] using KI,fun s hs=> ?_⟩;have dl:s<(Q fm).length:=WO▸hs
       have U4:s<(Go fm).length:=Nat.lt_trans dl Gc.2.1;simp only[X8,↓reduceIte]
       exact(Qc.2.2.2.2.1 s U4).trans (Gc.2.2.2.2 s dl)
     · have d7:a<m:=by omega
       obtain⟨jW,jR⟩:=C a d7
       have Xl:l a+3*B ⟨a,by omega⟩<P.1.length:=
        Bt jW (le_trans c8 (by rw[←f1];exact Nat.le_add_right _ _))
       refine⟨by simpa only[X8,Ea Ga] using Xl,fun s hs=> ?_⟩;simp only[X8,Ea Ga]
       exact(Qc.2.2.2.1 (l a+s) (by omega)).trans (jR s hs)
   · intro a b ha hb W5
     by_cases c9:b=m
     · subst b;have Ga:a<m:=by omega
       simp only[X8,Ea (Ch Ga),↓reduceIte];exact Bt (C a Ga).fst Qc.1
     · simp only[X8,Ea (show a≠m by omega),Ea c9];exact H a b (by omega) (by omega) W5
 obtain⟨U,l,hU0,hUR,hUA,C,H⟩:=R9 K.numFaces (Ej _);let P:ℕ:=U.length+2*K.numEdges+3
 let tail:Ls (FL 2):=if U[0]'hU0=yL then [qp] else []
 let W:Ls (FL 2):=(((U++[qf])++List.replicate P qp)++[qf])++tail;let L:ℕ:=W.length
 have RM:tail.length≤1:=by dsimp only[tail];split_ifs<;>simp
 have SH:L=U.length+P+2+tail.length:=by simp[L,W];omega
 have Qg:0<L:=by omega
 have VP:NeZero L:=⟨Bv Qg⟩
 have bN:∀ i (hi:i<U.length),W[i]'(by omega)=U[i]'hi:=by
   intro i hi;simp only[W]
   rw[A4 (by simp only[Ev,Ew];omega),A4 (by simp only[Ev,Ew];omega),A4 (by simp only[Ev,Ew];omega),
     A4 hi]
 have Gf:W[U.length]'(by omega)=qf:=by
   simp only[W]
   rw[A4 (by simp only[Ev,Ew];omega),A4 (by simp only[Ev,Ew];omega),A4 (by simp only[Ev,Ew];omega),
     A5 (Ej _)]
   simp
 have Rr:∀ t (ht:t<P),W[U.length+1+t]'(by omega)=qp:=by
   intro t ht;simp only[W]
   have ha:U.length+1+t<((U++[qf]++List.replicate P qp)++[qf]).length:=by simp;omega
   have hb:U.length+1+t<(U++[qf]++List.replicate P qp).length:=by simp;omega
   have hc:(U++[qf]).length≤U.length+1+t:=by simp
   rw[A4 ha,A4 hb,A5 hc];simp
 have Gd:W[U.length+1+P]'(by omega)=qf:=by
   simp only[W];have ha:U.length+1+P<((U++[qf]++List.replicate P qp)++[qf]).length:=by simp;omega
   have hb:(U++[qf]++List.replicate P qp).length≤U.length+1+P:=by simp;omega
   rw[A4 ha,A5 hb];simp
 have GL:qg W:=by
   have h1:qg (U++[qf]):=qq hUR (fun _ _ h2=>by simp at h2)
     (fun _ _=>by rw[hUA hU0];simp[qf,freeLiteralInv])
   have fd:qg (List.replicate P qp):=by intro i Vy WI;simp[qp,freeLiteralInv]
   have h2:qg ((U++[qf])++List.replicate P qp):=qq h1 fd (fun _ _=>by simp[qf,freeLiteralInv])
   have h3:qg (((U++[qf])++List.replicate P qp)++[qf]):=qq h2 (fun _ _ h=>by simp at h) (fun _ _=>by
     rw[A5 (by simp;omega)]
     simp[qf,freeLiteralInv])
   dsimp only[W,tail]
   split_ifs with h0
   · exact qq h3 (fun _ _ h=>by simp at h)
      (fun _ _=>by simp[qf,freeLiteralInv])
   · simpa using h3
 let U6:ZM L->FL 2:=fun z=>W[z.val]'(z.val_lt)
 have YX:∀ k:ℕ,U6 (k:ZM L)=W[k%L]'(An k Qg):=by intro k;dsimp only[U6];simp[ZMod.val_natCast]
 have fl:IsCyclicallyReducedWord U6:=by
   refine⟨Qg,fun z=> ?_⟩;have hz:z.val<L:=z.val_lt
   have gM:(z+1).val=(z.val+1)%L:=by
    have h1:((z.val+1:ℕ):ZM L)=z+1:=by simp
    rw[←h1,ZMod.val_natCast]
   dsimp only[U6]
   by_cases jW:z.val+1<L
   · have hm:(z+1).val=z.val+1:=by rw[gM,Ao jW]
     have Va:W[(z+1).val]'(z+1).val_lt=W[z.val+1]'jW:=by simp[hm]
     rw[Va];exact GL z.val hz jW
   · have q2:z.val=L-1:=by omega
     have Wv:(z+1).val=0:=by rw[gM,show z.val+1=L by omega,A3]
     have fu:W[(z+1).val]'(z+1).val_lt=U[0]'hU0:=by simp only[Wv];exact bN 0 hU0
     rw[fu]
     by_cases Kk:U[0]'hU0=yL
     · have J1:tail=[qp]:=Eb Kk
       have dQ:W[z.val]'hz=qp:=by
        have h1:W[L-1]'(Cf Qg Er)=qp:=by
         have Va:(((U++[qf])++List.replicate P qp)++[qf]).length≤L-1:=by dsimp only[L,W];rw[J1];simp
         dsimp only[W];exact(A5 Va).trans (by simp[J1])
        simpa only[q2] using h1
       rw[Kk,dQ];simp[yL,freeLiteralInv]
     · have J1:tail=[]:=Ea Kk
       have dQ:W[z.val]'hz=qf:=by
        have:z.val=U.length+1+P:=by simp[q2,SH,J1];omega
        simp only[this];exact Gd
       rw[dQ];simpa[qf,freeLiteralInv] using Kk
 have jE:IsPrimitiveWord U6:=by
   refine zW Qg U6 qp ((U.length+1:ℕ):ZM L) P ?_ ?_
   · intro t ht;rw[←Eh,YX];have jW:U.length+1+t<L:=by omega
     simp only[Ao jW];exact Rr t ht
   · intro j hrun;have hj:j.val<L:=j.val_lt
     have JJ:∀ t<P,W[(j.val+t)%L]'(An _ Qg)=qp:=by
      intro t ht;have h:=hrun t ht;rwa[←Bk j,←Eh,YX] at h
     have dy:j.val=U.length+1:=by
      by_cases Rx:j.val≤U.length
      · have ht:U.length-j.val<P:=by omega
        have h:=JJ (U.length-j.val) ht
        have hm:(j.val+(U.length-j.val))%L=U.length:=by
         rw[show j.val+(U.length-j.val)=U.length by omega,Ao (by omega)]
        simp only[hm,Gf,qf,qp,Prod.mk.injEq,and_true] at h;exact Ez (cA Fin.val h) (by simp)
      · by_cases dO:j.val=U.length+1
        · exact dO
        · by_cases dI:j.val≤U.length+1+P
          · have ht:U.length+1+P-j.val<P:=by omega
            have h:=JJ (U.length+1+P-j.val) ht
            have hm:(j.val+(U.length+1+P-j.val))%L=U.length+1+P:=by
             rw[show j.val+(U.length+1+P-j.val)=U.length+1+P by omega,Ao (by omega)]
            simp only[hm,Gd,qf,qp,Prod.mk.injEq,and_true] at h;exact Ez (cA Fin.val h) (by simp)
          · have ht:L+U.length-j.val<P:=by dsimp only[P] at*;omega
            have h:=JJ (L+U.length-j.val) ht
            have hm:(j.val+(L+U.length-j.val))%L=U.length:=by
             rw[show j.val+(L+U.length-j.val)=U.length+L by omega,Ap,Ao (by omega)]
            simp only[hm,Gf,qf,qp,Prod.mk.injEq,and_true] at h;exact Ez (cA Fin.val h) (by simp)
     rw[←Bk j,dy]
 have Us:∀ f:Fn K.numFaces,(o f).length≤2*K.numEdges:=by
   intro f;have Zy:=(z6 K.faceNext (I f)).2.2.1;rw[←List.toFinset_card_of_nodup Zy]
   exact(Finset.card_le_card (Finset.subset_univ _)).trans (by simp[Nat.mul_comm])
 let J:Fn K.numFaces->ℕ:=fun f=>L-(3*B f+((o f).length-1-B f))
 have JV:∀ f:Fn K.numFaces,0<J f:=by
   intro f;have h1:=(show l f.1+3*B f<U.length from(C f.1 f.2).fst);have h2:=Us f
   have:U.length+2*K.numEdges+3≤L:=by simp[L,W,P];omega
   dsimp only[J];omega
 let Y:Fn K.numEdges×Bool->ℕ:=fun d=>match K.leftFace d with
   | none=>1
   | some f=>
    let QN:=(o f).idxOf d
    if QN<B f then 3
    else if QN+1=(o f).length then J f
    else 1
 let el:Fn K.numEdges->ℕ:=fun e=>match K.leftFace (e,false),K.leftFace (e,true) with
   | some _,some _=>3| some _,none=>Y (e,false)| none,some _=>Y (e,true)| none,none=>1
 have XS:∀(d:Fn K.numEdges×Bool) (f:Fn K.numFaces),K.leftFace d=some f->el d.1=Y d:=by
   rintro⟨e,b⟩ f hf;have Qm:(e,b)∈o f:=(yk f (e,b)).mpr hf
   have hi:(o f).idxOf (e,b)<(o f).length:=List.idxOf_lt_length_of_mem Qm
   have jR:(o f)[(o f).idxOf (e,b)]'hi=(e,b):=List.getElem_idxOf hi;have Zp:=(S f).2.2 _ hi
   rw[jR] at Zp
   cases b
   · dsimp only[el];rw[hf]
     cases h1:K.leftFace (e,true) with
     | none=>rfl
     | some f₁=>
      have Q8:K.IsInternalDart (e,false):=⟨⟨f,hf⟩,⟨f₁,h1⟩⟩;simp only[Y,hf,Eb (Zp.mp Q8)]
   · dsimp only[el];rw[hf]
     cases h0:K.leftFace (e,false) with
     | none=>rfl
     | some f₀=>
      have Q8:K.IsInternalDart (e,true):=⟨⟨f,hf⟩,⟨f₀,h0⟩⟩;simp only[Y,hf,Eb (Zp.mp Q8)]
 let X:Fn K.numFaces->ℕ->ℕ:=fun f QN=>if QN≤B f then l f.1+3*QN else l f.1+3*B f+(QN-B f)
 let ds:Fn K.numEdges×Bool->ZM L:=fun d=>match K.leftFace d with
   | none=>0| some f=>((X f ((o f).idxOf d):ℕ):ZM L)
 refine⟨{
    numGens:=2
    relLen:=L,relator:=U6,cycReduced:=fl,edgeLen:=el
    edgeLen_pos:=fun e=>by
     dsimp only[el]
     cases h0:K.leftFace (e,false)<;>cases h1:K.leftFace (e,true)
     · exact Er
     · simp only[Y,h1];split_ifs<;>first|omega|exact JV _
     · simp only[Y,h0];split_ifs<;>first|omega|exact JV _
     · exact Bw 2
    faceOrient:=fun _=>true,dartStart:=ds
    face_perimeter:=fun f=>by
     have Zy:=(z6 K.faceNext (I f)).2.2.1
     have Ws:Finset.univ.filter (fun d=>K.leftFace d=some f)=(o f).toFinset:=by ext d;simp[yk f d]
     rw[Ws,List.sum_toFinset _ Zy];set n:=(o f).length;set k:=B f;have hk:k<n:=(S f).2.1
     have UA:((o f).map (fun d=>el d.1)).sum=∑ i∈Finset.range n,
       (if i<k then 3 else if i+1=n then J f else 1):=by
      have h1:(o f).map (fun d=>el d.1)=List.ofFn (fun i:Fn n=>
       if i.1<k then 3 else if i.1+1=n then J f else 1):=by
       apply List.ext_getElem (by simp[n])
       intro i Vy _;simp only[E3,B1];have Vg:i<(o f).length:=by simpa using Vy
       have ji:K.leftFace ((o f)[i]'Vg)=some f:=(yk f ((o f)[i]'Vg)).mp (by simp);rw[XS _ f ji]
       dsimp only[Y];rw[ji];dsimp only;rw[Zy.idxOf_getElem i Vg]
      have bt:∀(m:ℕ) (g:ℕ->ℕ),(List.ofFn (fun j:Fn m=>g j.1)).sum=∑ i∈Finset.range m,g i:=by
       intro m;induction m with
       | zero=>intro _;simp
       | succ m ih=>
        intro g;simp only[List.ofFn_succ',List.concat_eq_append,List.sum_append,Fin.val_castSucc,
         Fin.val_last,ih,Finset.sum_range_succ]
        simp only[Cr,List.sum_nil,add_zero]
      exact(cA List.sum h1).trans
       (bt n (fun i=>if i<k then 3 else if i+1=n then J f else 1))
     have gT:n-1+1=n:=by omega
     conv_lhs=>rw[UA,←gT,Finset.sum_range_succ]
     simp only[gT,show ¬(n-1<k) by omega,↓reduceIte]
     have fv:∀ r,r≤n-1->∑ i∈Finset.range r,(if i<k then 3 else if i+1=n then J f else 1)=
       if r≤k then 3*r else 3*k+(r-k):=by
      intro r;induction r with
      | zero=>intro _;simp
      | succ r ih=>
       intro hr;rw[Finset.sum_range_succ,ih (by omega),Ea (show r+1≠n by omega)]
       split_ifs<;>omega
     have bY:∑ i∈Finset.range (n-1),(if i<k then 3 else if i+1=n then J f else 1)=3*k+(n-1-k):=by
      rw[fv (n-1) (Ej _)];split_ifs<;>omega
     rw[bY]
     have:3*B f+((o f).length-1-B f)≤L:=by have:=JV f;dsimp only[J] at this;omega
     dsimp only[J];omega
    dartStart_faceNext:=fun d f ji=>by
     have Yz:=z6 K.faceNext (I f);have Qm:d∈o f:=(yk f d).mpr ji;set n:=(o f).length;set k:=B f
     have hk:k<n:=(S f).2.1;set i:=(o f).idxOf d;have hi:i<n:=List.idxOf_lt_length_of_mem Qm
     have jR:(o f)[i]'hi=d:=List.getElem_idxOf hi
     have Ys:K.faceNext d=(o f)[(i+1)%n]'(An _ (by omega)):=by
       have hs:=Yz.2.2.2.2.2 i (by rw[←Yz.2.1];exact hi)
       have hl:K.faceNext ((o f)[i]'hi)=K.faceNext d:=cA K.faceNext jR
       exact hl.symm.trans (hs.trans (by
     have qr:(i+1)%qA K.faceNext (I f)=(i+1)%(o f).length:=by rw[Yz.2.1]
     simp only[qr];rfl))
     have Sb:K.leftFace (K.faceNext d)=some f:=(K.leftFace_faceNext d).trans ji
     have GN:(o f).idxOf (K.faceNext d)=(i+1)%n:=by
       rw[Ys];exact Yz.2.2.1.idxOf_getElem ((i+1)%n) (An _ (by omega))
     rw[Eb rfl,XS d f ji];simp only[ds,ji,Sb,GN,Y]
     change((X f ((i+1)%n):ℕ):ZM L)=((X f i:ℕ):ZM L)+
        (((if i<k then 3 else if i+1=n then J f else 1):ℕ):ZM L)
     rw[←Eh]
     by_cases q2:i+1=n
     · rw[q2,A3,Ea (by omega),Eb rfl]
       have Wr:X f i+J f=l f.1+L:=by
        have:=JV f;dsimp only[X,J] at this ⊢
        split_ifs<;>omega
       have c6:X f 0=l f.1:=by simp[X]
       rw[c6,Wr,Eh,(ZMod.natCast_self L),Ex]
     · rw[Ao (by omega),Ea q2]
       congr 1;dsimp only[X];split_ifs<;>omega
    shared_edge_label:=fun e f₀ f₁ t ht hf₀ hf₁=>by
     have Gp:el e=3:=by dsimp only[el];rw[hf₀,hf₁]
     rw[Gp] at ht ⊢
     have Js:∀(b:Bool) (fb:Fn K.numFaces),K.leftFace (e,b)=some fb->∀ s (hs:s<3),
       let ib:=(o fb).idxOf (e,b)
       ib<B fb∧
       l fb.1+3*ib+s<U.length∧
       ds (e,b)+(s:ZM L)=((l fb.1+3*ib+s:ℕ):ZM L)∧
       U6 (ds (e,b)+(s:ZM L))=(dt (e,b))[s]'(by rw[(q _).1];exact hs):=by
      intro b fb hfb s hs;have Qm:(e,b)∈o fb:=(yk fb (e,b)).mpr hfb;set ib:=(o fb).idxOf (e,b)
      have gf:ib<(o fb).length:=List.idxOf_lt_length_of_mem Qm
      have jR:(o fb)[ib]'gf=(e,b):=List.getElem_idxOf gf
      have Q8:K.IsInternalDart (e,b):=by
       cases b
       · exact⟨⟨fb,hfb⟩,⟨f₁,hf₁⟩⟩
       · exact⟨⟨fb,hfb⟩,⟨f₀,hf₀⟩⟩
      have KY:ib<B fb:=((S fb).2.2 ib gf).mp (jR.symm▸Q8)
      have d1:l fb.1+3*ib+s<U.length:=by
       have:=(show l fb.1+3*B fb<U.length from(C fb.1 fb.2).fst);omega
      have UZ:ds (e,b)+(s:ZM L)=((l fb.1+3*ib+s:ℕ):ZM L):=by simp only[ds,hfb,X];rw[Eb (Bu KY),←Eh]
      refine⟨KY,d1,UZ,?_⟩;rw[UZ,YX];have Gq:l fb.1+3*ib+s<L:=by omega
      have fI:W[(l fb.1+3*ib+s)%L]'(An _ Qg)=U[l fb.1+(3*ib+s)]'(by omega):=by
       have hm:(l fb.1+3*ib+s)%L=l fb.1+(3*ib+s):=by rw[Ao Gq,Ee]
       simp only[hm];exact bN _ (by omega)
      rw[fI,(C fb.1 fb.2).snd (3*ib+s) (show 3*ib+s<3*B fb by omega)];simp only[Q,B1]
      have ZW:(3*ib+s)/3=ib:=by omega
      have Ze:(3*ib+s)%3=s:=by omega
      have Wu:∀(a:ℕ) (b0:a=ib) (ha:a<(o fb).length)
       (r:ℕ) (hr:r=s) (GQ:r<(dt ((o fb)[a]'ha)).length),
       (dt ((o fb)[a]'ha))[r]'GQ=(dt (e,b))[s]'(by rw[(q _).1];exact hs):=by
       intro a b0 ha r hr _;subst b0;subst hr
       exact(show ∀ d₁ d₂,d₁=d₂->∀(h₁:r<(dt d₁).length) (h₂:r<(dt d₂).length),
        (dt d₁)[r]'h₁=(dt d₂)[r]'h₂ from fun _ _ g _ _=>by subst g;rfl) _ _ jR _ _
      exact Wu _ ZW _ _ Ze _
     obtain⟨_,_,_,ZE⟩:=Js false f₀ hf₀ t ht;obtain⟨_,_,_,YO⟩:=Js true f₁ hf₁ (3-1-t) (by omega)
     simp only[dartRelatorLabel,dartRelatorSlot,↓reduceIte,ZE,YO]
     have hr:=a5 e (3-1-t) (by omega) (by rw[(q _).1];omega) (by rw[(q _).1];omega)
     rw[hr];apply cA freeLiteralInv
     have Wu:∀(a b:ℕ),a=b->∀(h1:a<(dt (e,false)).length)
        (h2:b<(dt (e,false)).length),(dt (e,false))[a]'h1=(dt (e,false))[b]'h2:=
       fun a _ W5 _ _=>by subst W5;rfl
     exact(Wu t (2-(3-1-t)) (by omega) _ _).symm
    shared_edge_reduced:=fun e f₀ f₁ t ht hf₀ hf₁=>by
     apply zY jE
     have Gp:el e=3:=by simp[el,hf₀,hf₁]
     rw[Gp] at ht ⊢;set Jx:=(o f₀).idxOf (e,false);set yw:=(o f₁).idxOf (e,true)
     have SO:(e,false)∈o f₀:=(yk f₀ _).mpr hf₀;have bq:(e,true)∈o f₁:=(yk f₁ _).mpr hf₁
     have XJ:Jx<(o f₀).length:=List.idxOf_lt_length_of_mem SO
     have WP:yw<(o f₁).length:=List.idxOf_lt_length_of_mem bq
     have R2:Jx<B f₀:=((S f₀).2.2 Jx XJ).mp ((List.getElem_idxOf XJ).symm▸⟨⟨f₀,hf₀⟩,⟨f₁,hf₁⟩⟩)
     have bF:yw<B f₁:=((S f₁).2.2 yw WP).mp ((List.getElem_idxOf WP).symm▸⟨⟨f₁,hf₁⟩,⟨f₀,hf₀⟩⟩)
     simp only[dartRelatorSlot,↓reduceIte,ds,hf₀,hf₁,X];rw[Eb (Bu R2),Eb (Bu bF),←Eh,←Eh];intro qr
     have GS:l f₀.1+3*Jx+t<L:=by have:=(show l f₀.1+3*B f₀<U.length from(C f₀.1 f₀.2).fst);omega
     have Wt:l f₁.1+3*yw+(3-1-t)<L:=by
      have:=(show l f₁.1+3*B f₁<U.length from(C f₁.1 f₁.2).fst);omega
     have hv:=cA ZMod.val qr;rw[Bi GS,Bi Wt] at hv;rcases lt_trichotomy f₀.1 f₁.1 with jW|b1|hgt
     · have:l f₀.1+3*B f₀<l f₁.1:=H f₀.1 f₁.1 f₀.2 f₁.2 jW;omega
     · have hf:f₀=f₁:=fx b1;subst hf
       have g4:Jx≠yw:=fun h=>by
        have fu:(o f₀)[Jx]'XJ=(e,false):=List.getElem_idxOf XJ
        have c7:(o f₀)[yw]'WP=(e,true):=List.getElem_idxOf WP
        have:(e,false)=(e,true):=by rw[←fu,←c7];simp[h]
        exact Bool.noConfusion (cA Prod.snd this)
       omega
     · have:l f₁.1+3*B f₁<l f₀.1:=H f₁.1 f₀.1 f₁.2 f₀.2 hgt;omega},
   rfl,jE,fun _=>rfl⟩
private lemma pPrB {K : Ah} (h : K.IsPositiveOneRelatorRealizable) :K.IsBoundedDualBipartite:=by
 rcases h with⟨R,ju⟩
 refine⟨R.faceOrient,fun e f₀ f₁ hf₀ hf₁ qr=> ?_⟩
 have j5:=cA Prod.snd (R.shared_edge_label e f₀ f₁ 0 (R.edgeLen_pos e) hf₀ hf₁)
 cases ho:R.faceOrient f₀<;>
  simp only[dartRelatorLabel,freeLiteralInv,←qr,ho,Bool.false_eq_true,↓reduceIte] at j5
 · rw[ju _,ju _] at j5;cases j5
 · rw[ju _,ju _] at j5;cases j5
private abbrev zI (N : ℕ) (hN : 3 ≤ N) :zc:=
 let src:Fn (2*N)×Bool->Fn (N+1):=fun d=>if h:d.1.1<N then
   if d.2 then⟨(d.1.1+1)%N,by have:=An (d.1.1+1) (by omega:0<N);omega⟩
   else⟨d.1.1,by omega⟩
  else if d.2 then⟨N,by omega⟩ else⟨d.1.1-N,by have:=d.1.2;omega⟩
 let lf:Fn (2*N)×Bool->Op (Fn N):=fun d=>if h:d.1.1<N then if d.2 then none else some ⟨d.1.1,h⟩
  else if d.2 then some ⟨d.1.1-N,by have:=d.1.2;omega⟩
   else some ⟨(d.1.1-N+N-1)%N,An _ (show 0<N by omega)⟩
 let qF0:Op (Fn N)->Ls (Fn (2*N)×Bool):=fun o=>match o with
  | some f=>
   [(⟨N+f.1,by have:=f.2;omega⟩,true),(⟨f.1,by have:=f.2;omega⟩,false),
    (⟨N+(f.1+1)%N,by have:=An (f.1+1) (by omega:0<N);omega⟩,false)]
  | none=>
   List.ofFn (fun i:Fn N=>(⟨(N-i.1)%N,by have:=An (N-i.1) (show 0<N by omega);omega⟩,true))
 let qP0:Fn (2*N)×Bool->ℕ:=fun d=>if d.1.1<N then if d.2 then(N-d.1.1)%N else 1
  else if d.2 then 0 else 2
 let qV0:Fn (N+1)->Ls (Fn (2*N)×Bool):=fun v=>if hv:v.1<N then
   [(⟨v.1,by omega⟩,false),(⟨N+v.1,by omega⟩,false),
    (⟨(v.1+N-1)%N,by have:=An (v.1+N-1) (show 0<N by omega);omega⟩,true)]
  else List.ofFn (fun i:Fn N=>(⟨N+i.1,by have:=i.2;omega⟩,true))
 let qQ0:Fn (2*N)×Bool->ℕ:=fun d=>if d.1.1<N then if d.2 then 2 else 0
  else if d.2 then d.1.1-N else 1
 have q:∀ k<N,((k+N-1)%N+1)%N=k:=fun k hk=>by
  rw[Eo,show k+N-1+1=k+N by omega,Ap,Ao hk]
 have l:∀ k<N,((k+1)%N+N-1)%N=k:=fun k hk=>by
  by_cases q2:k+1=N
  · rw[q2,A3,Ey,Ao (show N-1<N by omega)];omega
  · rw[Ao (show k+1<N by omega),show k+1+N-1=k+N by omega,Ap,Ao hk]
 have B:∀ k<N,(N-(N-k)%N)%N=k:=fun k hk=>by
  by_cases WG:k=0
  · subst WG;simp
  · rw[Ao (show N-k<N by omega),show N-(N-k)=k by omega,Ao hk]
 {
  V:=N+1
  E:=2*N,F:=N
  faces_pos:=by omega
  euler:=by omega
  src:=src,lf:=lf,qF0:=qF0,qP0:=qP0
  hfpos:=fun⟨e,b⟩=>by
   by_cases h:e.1<N<;>cases b<;>simp[qP0,lf,qF0,h,Nat.mod_lt _ (show 0<N by omega)]
  hfget:=fun⟨e,b⟩=>by
   by_cases h:e.1<N<;>cases b
   · simp[qP0,lf,qF0,h]
   · simp[qP0,lf,qF0,h,B e.1 h]
   · simp[qP0,lf,qF0,h,Fin.ext_iff,q (e.1-N) (by omega)];omega
   · simp[qP0,lf,qF0,h,Fin.ext_iff];omega
  hftag:=by
   rintro(_|f) i hi
   · simp only[qF0,B4] at hi;simp[qF0,lf,Nat.mod_lt _ (show 0<N by omega)]
   · rcases i with _|_|_|i
     · simp[qF0,lf]
     · simp[qF0,lf,f.2]
     · have hm:(f.1+1)%N<N:=An _ (show 0<N by omega)
       simp[qF0,lf,show ¬(N+(f.1+1)%N<N) by omega,l f.1 f.2]
     · simp[qF0] at hi;omega
  qfd:=by
   rintro(_|f)
   · rw[E6]
     intro⟨a,ha⟩ ⟨b,hb⟩ qr
     simp only[qF0,B4] at ha hb;have hv:(N-a)%N=(N-b)%N:=by simpa[qF0,Fin.ext_iff] using qr
     exact fx (by have h1:=B a ha;have h2:=B b hb;rw[hv] at h1;exact h1.symm.trans h2)
   · simp[qF0,Fin.ext_iff];omega
  qfn:=by
   rintro(_|f)
   · simp[qF0];omega
   · simp[qF0]
  qfc:=by
   rintro(_|f) i hi
   · simp only[qF0,B4] at hi
     simp only[qF0,B1,B4,dartRev,Equiv.coe_fn_mk,
      Bool.not_true,src,An _ (show 0<N by omega),↓reduceDIte,↓reduceIte,
      Bool.false_eq_true,Aw]
     by_cases C:i=0
     · subst C
       rw[Nat.sub_zero,A3,Ey,Ao (show 1<N by omega),
        Ao (show N-1<N by omega),show N-1+1=N by omega,A3]
     · rw[Ao (show N-i<N by omega)]
       by_cases bm:i+1=N
       · rw[bm,A3,Nat.sub_zero,A3,Ey,Ao (show 1<N by omega)];omega
       · rw[Ao (show i+1<N by omega),Ao (show N-(i+1)<N by omega),
          show N-(i+1)+1=N-i by omega,Ao (show N-i<N by omega)]
   · have hm:(f.1+1)%N<N:=An _ (show 0<N by omega);rcases i with _|_|_|i
     · simp[qF0,dartRev,src,f.2]
     · simp[qF0,dartRev,src,f.2,show ¬(N+(f.1+1)%N<N) by omega]
     · simp[qF0,dartRev,src,show ¬(N+(f.1+1)%N<N) by omega]
     · simp[qF0] at hi;omega
  qV0:=qV0,qQ0:=qQ0
  hvpos:=fun⟨e,b⟩=>by
   have he:=e.2
   by_cases h:e.1<N<;>cases b<;>simp[qQ0,src,qV0,h,Nat.mod_lt _ (show 0<N by omega),
     show ¬e.1<N->e.1-N<N by omega]
  hvget:=fun⟨e,b⟩=>by
   by_cases h:e.1<N<;>cases b
   · simp[qQ0,src,qV0,h]
   · simp[qQ0,src,qV0,h,Nat.mod_lt _ (show 0<N by omega),l e.1 h]
   · have hs:e.1-N<N:=by omega
     simp[qQ0,src,qV0,h,hs,Fin.ext_iff];omega
   · simp[qQ0,src,qV0,h,Fin.ext_iff];omega
  hvtag:=fun v i hi=>by
   by_cases hv:v.1<N
   · rcases i with _|_|_|i
     · simp[qV0,hv,src]
     · simp[qV0,hv,src]
     · simp[qV0,hv,src,Nat.mod_lt _ (show 0<N by omega),q v.1 hv]
     · simp[qV0,hv] at hi;omega
   · simp only[qV0,hv,↓reduceDIte,B4] at hi;simp[qV0,hv,src,Fin.ext_iff];omega
  qvd:=fun v=>by
   by_cases hv:v.1<N
   · have hm:(v.1+N-1)%N<N:=An _ (show 0<N by omega);simp[qV0,hv,Fin.ext_iff];omega
   · rw[E6]
     intro⟨a,ha⟩ ⟨b,hb⟩ qr
     simp only[qV0,hv,↓reduceDIte,B4] at ha hb
     have:N+a=N+b:=by simpa[qV0,hv,Fin.ext_iff] using qr
     exact fx (Nat.add_left_cancel this)
  qvn:=fun v=>by
   by_cases hv:v.1<N
   · simp[qV0,hv]
   · simp[qV0,hv];omega
  qvr:=fun v i hi=>by
   by_cases hv:v.1<N
   · have hm:(v.1+N-1)%N<N:=An _ (show 0<N by omega);rcases i with _|_|_|i
     · simp[qV0,hv,dartRev,lf,qP0,qF0]
     · simp[qV0,hv,dartRev,lf,qP0,qF0,hm,q v.1 hv]
     · simp only[qV0,hv,↓reduceDIte,B2,B3,A3,Az,B0,dartRev,Equiv.coe_fn_mk,
        Bool.not_false,lf,qP0,↓reduceIte,qF0,B4,B1,
        Prod.mk.injEq,and_true,Aw]
       by_cases Ve:v.1=0
       · rw[Ve];simp[Nat.mod_eq_of_lt (show 1<N by omega),Nat.mod_eq_of_lt (show N-1<N by omega)]
       · rw[Ao (show N-v.1<N by omega)]
         by_cases RY:v.1=1
         · rw[RY];simp[show N-1+1=N by omega]
         · rw[Ao (show N-v.1+1<N by omega),Ao (show N-(N-v.1+1)<N by omega)]
           have:(v.1+N-1)%N=v.1-1:=by rw[show v.1+N-1=(v.1-1)+N by omega,Ap,Ao (by omega)]
           rw[this];omega
     · simp[qV0,hv] at hi;omega
   · simp only[qV0,hv,↓reduceDIte,B4] at hi;have hm:(i+1)%N<N:=An _ (show 0<N by omega)
     simp[qV0,hv,dartRev,lf,qP0,qF0,show ¬(N+(i+1)%N<N) by omega,l i hi]
  conn:=fun u v=>by
   let r:Fn (N+1)->Fn (N+1)->Prop:=fun a b=>∃ d:Fn (2*N)×Bool,src d=a∧src (dartRev (2*N) d)=b
   have G:∀ x:Fn (N+1),Am r ⟨N,by omega⟩ x:=fun x=>by
    by_cases hx:x.1<N
    · exact D6 ⟨(⟨N+x.1,by omega⟩,true),by simp[src],by simp[src,dartRev]⟩
    · have he:x=⟨N,by omega⟩:=fx (by dsimp only;have:=x.2;omega)
      exact he▸D5
   exact D7
    (yr (fun _ _ ⟨d,a,b⟩=>⟨dartRev _ d,b,by rwa[zT]⟩) (G u))
    (G v)}
private abbrev wDk (N : ℕ) (hN : 3 ≤ N) :Ah:= zc.qtd (zI N hN)
private lemma pWhP (N : ℕ) (hN : 3 ≤ N) :
 (wDk N hN).IsWheelDisk N∧(wDk N hN).HasSingleInternalArcFaces∧
  (wDk N hN).IsTwoGenPrimitiveRealizable:=by
 let K:=wDk N hN;have _:K.numVertices=N+1:=rfl;have _:K.numEdges=2*N:=rfl;have _:K.numFaces=N:=rfl
 have J4:∀ v:Fn (N+1),K.vertexDegree v=if v.1<N then 3 else N:=fun v=>by
  rw[show K.vertexDegree v=((zI N hN).qV0 v).length from zc.qvd1 (zI N hN) v]
  by_cases hv:v.1<N<;>simp[zI,hv]
 have YE:∀ f:Fn N,K.faceDegree f=3:=fun f=>by
  rw[show K.faceDegree f=((zI N hN).qF0 (some f)).length from zc.qfd1 (zI N hN) f];rfl
 have yf:∀ o:Op (Fn N),(((zI N hN).qF0 o).map (zI N hN).src).Nodup:=by
  rintro(_|f)
  · rw[E6]
    intro⟨a,ha⟩ ⟨b,hb⟩ qr
    simp only[zI,B5,B4] at ha hb
    have hv:((N-a)%N+1)%N=((N-b)%N+1)%N:=by
     simpa[zI,Nat.mod_lt _ (show 0<N by omega),Fin.ext_iff] using qr
    rw[Eo,Eo] at hv
    have Zm:∀ k<N,(N-k+1)%N=if k=0 then 1 else if k=1 then 0 else N+1-k:=by
     intro k hk;split_ifs with h0 h1
     · subst h0;rw[Nat.sub_zero,Nat.add_mod_left,Ao (by omega)]
     · subst h1;rw[show N-1+1=N by omega,A3]
     · rw[show N-k+1=N+1-k by omega,Ao (by omega)]
    rw[Zm a ha,Zm b hb] at hv
    exact fx (by dsimp only;split_ifs at hv<;>omega)
  · have hm:(f.1+1)%N<N:=An _ (show 0<N by omega)
    have jo:f.1≠(f.1+1)%N:=by
     by_cases hl:f.1+1=N
     · rw[hl,A3];omega
     · rw[Ao (by omega)];omega
    simp[zI,f.2,show ¬(N+(f.1+1)%N<N) by omega,Fin.ext_iff,jo];omega
 have Yg:K.IsWeinbaumDiskShape:=⟨fun v hv=>by rw[J4 v] at hv;split_ifs at hv<;>omega,
   fun v hv=>by rw[J4 v] at hv;split_ifs at hv<;>omega,
   fun f d₁ d₂ h₁ h₂ hs=>zc.qfi1 (zI N hN) (some f) (yf (some f)) h₁ h₂ hs⟩
 have bS:K.IsVertexThreeConnected:=by
  refine⟨by change 4≤N+1;omega,fun a b u v Uv hub hva Vo=> ?_⟩
  let l:Fn (N+1):=⟨N,by omega⟩
  have VH:∀ x:Fn (N+1),x.1<N->K.Adj x l:=fun x hx=>⟨(⟨N+x.1,by omega⟩,false),
    by simp[K,wDk,zc.qtd,zI],
    by simp[K,wDk,zc.qtd,zI,PlanarDiskComplex.dst,dartRev,l]⟩
  have V2:∀(i:ℕ) (hi:i<N),K.Adj ⟨i,by omega⟩ ⟨(i+1)%N,by
   have:=An (i+1) (by omega:0<N);omega⟩:=fun i hi=>
   ⟨(⟨i,by omega⟩,false),by simp[K,wDk,zc.qtd,zI,hi],
    by simp[K,wDk,zc.qtd,zI,PlanarDiskComplex.dst,dartRev,hi]⟩
  by_cases I:l≠a∧l≠b
  · have gd:∀ x:Fn (N+1),x≠a->x≠b->q1 K a b x l:=fun x xa xb=>by
     by_cases hx:x.1<N
     · exact z7 xa xb I.1 I.2 (VH x hx)
     · have:x=l:=fx (by have:=x.2;dsimp only[l];omega)
       rw[this];exact D5
    exact D7 (gd u Uv hub) (ya (gd v hva Vo))
  · have O:∀(c:ℕ),c<N->(∀ x:Fn (N+1),x.1<N->x.1≠c->x≠a∧x≠b)->
     u.1<N->u.1≠c->v.1<N->v.1≠c->q1 K a b u v:=by
     intro c b2 J3 H huc C hvc
     let rV:ℕ->Fn (N+1):=fun t=>⟨(c+1+t)%N,by have:=An (c+1+t) (by omega:0<N);omega⟩
     have P:∀ t<N-1,rV t≠a∧rV t≠b:=fun t ht=>by
      refine J3 (rV t) (An _ (show 0<N by omega)) ?_;dsimp only[rV]
      by_cases hl:c+1+t<N
      · rw[Ao hl];omega
      · rw[show c+1+t=(c+1+t-N)+N by omega,Ap,Ao (by omega)];omega
     have gp:∀ t<N-1,q1 K a b (rV 0) (rV t):=by
      intro t;induction t with
      | zero=>intro _;exact D5
      | succ t ih=>
       intro ht
       refine D4 (ih (by omega))
         ⟨(P t (by omega)).1,(P t (by omega)).2,(P (t+1) ht).1,(P (t+1) ht).2,?_⟩
       have Rv:=V2 ((c+1+t)%N) (An _ (show 0<N by omega))
       have Xl:((c+1+t)%N+1)%N<N+1:=Nat.lt_succ_of_lt (An _ (by omega))
       have Kr:(⟨((c+1+t)%N+1)%N,Xl⟩:Fn (N+1))=rV (t+1):=fx (by dsimp only[rV];rw[Eo,Nat.add_assoc])
       rwa[Kr] at Rv
     have Jt:∀ x:Fn (N+1),x.1<N->x.1≠c->∃ t<N-1,rV t=x:=fun x hx q=>⟨(x.1+N-(c+1))%N,by
       by_cases Va:c+1≤x.1
       · rw[show x.1+N-(c+1)=(x.1-(c+1))+N by omega,Ap,Ao (by omega)];omega
       · rw[Ao (by omega)];omega,
       fx (by dsimp only[rV];rw[Nat.add_mod_mod,show c+1+(x.1+N-(c+1))=x.1+N by omega,Ap,Ao hx])⟩
     obtain⟨tu,a0,B⟩:=Jt u H huc;obtain⟨tv,T,r⟩:=Jt v C hvc;rw[←B,←r]
     exact D7 (ya (gp tu a0)) (gp tv T)
    have H:u.1<N:=by
     by_contra h;exact I ((show u=l from fx (by have:=u.2;dsimp only[l];omega))▸⟨Uv,hub⟩)
    have C:v.1<N:=by
     by_contra h;exact I ((show v=l from fx (by have:=v.2;dsimp only[l];omega))▸⟨hva,Vo⟩)
    have G:∀ x:Fn (N+1),x.1<N->x≠l:=fun x hx h=>by
     rw[h] at hx;dsimp only[l] at hx;omega
    have bI:∃ c<N,c≠u.1∧c≠v.1:=by
     obtain h0|h1|h2:=zz u.1 v.1 [0] [1] [2] (by simp) (by simp) (by simp)
     · exact⟨0,by omega,(h0 0 (by simp)).1,(h0 0 (by simp)).2⟩
     · exact⟨1,by omega,(h1 1 (by simp)).1,(h1 1 (by simp)).2⟩
     · exact⟨2,by omega,(h2 2 (by simp)).1,(h2 2 (by simp)).2⟩
    obtain⟨c0,Yv,J,RH⟩:=bI
    by_cases h1:l=a
    · by_cases U:b.1<N
      · exact O b.1 U (fun x hx q=>⟨h1▸G x hx,fun h=>q (cA Fin.val h)⟩)
         H (fun h=>hub (fx h)) C (fun h=>Vo (fx h))
      · have Z:b=l:=fx (by have:=b.2;dsimp only[l];omega)
        exact O c0 Yv (fun x hx _=>⟨h1▸G x hx,Z▸G x hx⟩) H J.symm C RH.symm
    · have h2:l=b:=Decidable.byContradiction (fun h=>I ⟨h1,h⟩)
      by_cases X:a.1<N
      · exact O a.1 X (fun x hx q=>⟨fun h=>q (cA Fin.val h),h2▸G x hx⟩)
         H (fun h=>Uv (fx h)) C (fun h=>hva (fx h))
      · have S:a=l:=fx (by have:=a.2;dsimp only[l];omega)
        exact O c0 Yv (fun x hx _=>⟨S▸G x hx,h2▸G x hx⟩) H J.symm C RH.symm
 have YQ:K.IsSimple3ConnectedPolyhedral:={
   loop_free:=fun⟨e,b⟩ h=>by
    have hv:=cA Fin.val h
    by_cases he:e.1<N<;>cases b<;>simp only[K,wDk,zc.qtd,zI,PlanarDiskComplex.dst,
      dartRev,Equiv.coe_fn_mk,Bool.not_false,Bool.not_true,he,↓reduceDIte,↓reduceIte,
      Bool.false_eq_true] at hv
    · by_cases hl:e.1+1=N
      · rw[hl,A3] at hv;omega
      · rw[Ao (by omega)] at hv;omega
    · by_cases hl:e.1+1=N
      · rw[hl,A3] at hv;omega
      · rw[Ao (by omega)] at hv;omega
    · have:=e.2;omega
    · have:=e.2;omega
   no_parallel_edges:=fun _ _ hs hd=>by
    refine zc.qnp1 (zI N hN) (fun v=> ?_) hs hd;apply List.Nodup.of_map (fun x:Fn (N+1)=>x.1);rw[C4]
    by_cases hv:v.1<N
    · have hm:(v.1+N-1)%N<N:=An _ (show 0<N by omega)
      have h1:(v.1+1)%N≠N:=Ch (An _ (show 0<N by omega))
      have h2:(v.1+1)%N≠(v.1+N-1)%N:=by
       intro qr;have ha:((v.1+1)%N+1)%N=((v.1+N-1)%N+1)%N:=by rw[qr]
       rw[Eo,Eo,show v.1+N-1+1=v.1+N by omega,Ap,show v.1+1+1=v.1+2 by omega] at ha
       by_cases jW:v.1+2<N
       · rw[Ao jW,Ao hv] at ha;omega
       · rw[show v.1+2=(v.1+2-N)+N by omega,Ap,Ao (by omega),Ao hv] at ha;omega
      simp[zI,hv,hm,dartRev,h1,h2];omega
    · rw[E6]
      intro⟨a,ha⟩ ⟨b,hb⟩ qr
      simp only[zI,hv,↓reduceDIte,B5,B4] at ha hb;exact fx (by simpa[zI,hv,dartRev] using qr)
   min_degree_three:=fun v=>by rw[J4 v];split_ifs<;>omega
   simple_outer:=fun d₁ d₂ h₁ h₂ hs=>zc.qfi1 (zI N hN) none (yf none) h₁ h₂ hs
   three_connected:=bS}
 have G6:K.IsWheelDisk N:=by
  refine⟨hN,rfl,rfl,rfl,Yg,YQ,YE,⟨N,by omega⟩,?_,?_,?_⟩
  · rintro⟨⟨e,b⟩,hs,ji⟩
    by_cases he:e.1<N<;>cases b<;>simp[K,wDk,zc.qtd,zI,he,Fin.ext_iff] at hs ji
    have:=An (e.1+1) (by omega:0<N);omega
  · rw[J4];simp
  · intro v jo;have hv:v.1<N:=by by_contra h;exact jo (fx (by dsimp only;have:=v.2;omega))
    refine⟨⟨(⟨(v.1+N-1)%N,by have:=An (v.1+N-1) (by omega:0<N);omega⟩,true),?_,?_⟩,by rw[J4,Eb hv]⟩
    · simp[K,wDk,zc.qtd,zI,Nat.mod_lt _ (show 0<N by omega),Nat.mod_add_mod,
       show v.1+N-1+1=v.1+N by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hv]
    · simp[K,wDk,zc.qtd,zI,Nat.mod_lt _ (show 0<N by omega)]
 have S7:K.HasSingleInternalArcFaces:=by
  intro f
  have Q:∀ d:Fn (2*N)×Bool,K.leftFace d=some f->
   (¬K.IsInternalDart d↔d=(⟨f.1,by have:=f.2;omega⟩,false)):=by
   intro⟨e,b⟩ ji
   by_cases he:e.1<N<;>cases b
   · have Y:e.1=f.1:=by
      simpa[K,wDk,zc.qtd,zI,he,Fin.ext_iff] using ji
     have Wg:¬K.IsInternalDart (e,false):=by rintro⟨_,g,hg⟩;simp[K,wDk,zc.qtd,zI,dartRev,he] at hg
     exact⟨fun _=>px (fx Y) rfl,fun _=>Wg⟩
   · simp[K,wDk,zc.qtd,zI,he] at ji
   · have Vg:K.IsInternalDart (e,false):=⟨⟨f,ji⟩,⟨⟨e.1-N,by have:=e.2;omega⟩,
      by simp[K,wDk,zc.qtd,zI,dartRev,he]⟩⟩
     exact⟨fun h=>Ez Vg h,fun h=>by have:=cA (fun x=>x.1.1) h;dsimp at this;omega⟩
   · have Vg:K.IsInternalDart (e,true):=⟨⟨f,ji⟩,⟨⟨(e.1-N+N-1)%N,An _ (show 0<N by omega)⟩,
       by simp[K,wDk,zc.qtd,zI,dartRev,he]⟩⟩
     exact⟨fun h=>Ez Vg h,fun h=>Bool.noConfusion (cA Prod.snd h)⟩
  have gX:K.leftFace (⟨f.1,by have:=f.2;omega⟩,false)=some f:=by simp[K,wDk,zc.qtd,zI,f.2]
  exact⟨⟨(⟨f.1,by have:=f.2;omega⟩,false),gX,(Q _ gX).mpr rfl⟩,
   fun d₁ d₂ h₁ h₂ jn _ jC _=>((Q d₁ h₁).mp jn).trans ((Q d₂ h₂).mp jC).symm⟩
 exact⟨G6,S7,pSiA K Yg S7⟩
private lemma pOwN (k : ℕ) : ¬(wDk (2*k+3) (by omega)).IsPositiveOneRelatorRealizable:=by
 intro ju;obtain⟨R,ju⟩:=ju;obtain⟨col0,l⟩:=pPrB ⟨R,ju⟩;let N:=2*k+3;let col:Fn N->Bool:=col0
 have o:∀(e:Fn (2*N)) (f₀ f₁:Fn N),(wDk N (by omega)).leftFace (e,false)=some f₀->
  (wDk N (by omega)).leftFace (e,true)=some f₁->col f₀≠col f₁:=l
 have jb:∀ i (hi:i+1<N),col ⟨i+1,hi⟩=!col ⟨i,by omega⟩:=by
  intro i hi;let e:Fn (2*N):=⟨N+(i+1),by omega⟩
  have hf₀:(wDk N (by omega)).leftFace (e,false)=some (⟨i,by omega⟩:Fn N):=by
    simp[wDk,zc.qtd,zI,e,Nat.add_mod_right,Nat.mod_eq_of_lt (show i<N by omega)]
  have hf₁:(wDk N (by omega)).leftFace (e,true)=some ⟨i+1,hi⟩:=by simp[wDk,zc.qtd,zI,e]
  have jo:=o e _ _ hf₀ hf₁
  cases h0:col ⟨i,by omega⟩<;>cases h1:col ⟨i+1,by omega⟩<;>simp_all
 have K4:∀ m (hm:2*m<N),col ⟨2*m,hm⟩=col ⟨0,by omega⟩:=by
  intro m;induction m with
  | zero=>intro _;rfl
  | succ m ih=>
   intro hm;have yO:2*m+1+1<N:=by omega
   rw[show(⟨2*(m+1),hm⟩:Fn N)=⟨2*m+1+1,yO⟩ from fx (by dsimp only;omega),
     jb (2*m+1) yO,jb (2*m) (by omega),Bool.not_not,ih (by omega)]
 have q2:=K4 (k+1) (by omega);let e0:Fn (2*N):=⟨N,by omega⟩
 have hf₀:(wDk N (by omega)).leftFace (e0,false)=some (⟨2*(k+1),by omega⟩:Fn N):=by
   simp[wDk,zc.qtd,zI,e0,Fin.ext_iff,Nat.mod_eq_of_lt (show N-1<N by omega)];omega
 have hf₁:(wDk N (by omega)).leftFace (e0,true)=some (⟨0,by omega⟩:Fn N):=by simp[wDk,zc.qtd,zI,e0]
 exact o e0 _ _ hf₀ hf₁ q2
private def z5 (e : ℕ) :Fn 6×Fn 6:=
 match e with
 | 0=>(0,1)|1=>(1,2)|2=>(2,0)|3=>(0,5)|4=>(5,1)|5=>(1,3)
 | 6=>(3,2)|7=>(2,4)|8=>(4,0)|9=>(3,4)|10=>(4,5)|_=>(5,3)
private def jj (e : ℕ) (b : Bool) :Op (Fn 7):=
 match e,b with
 | 0,false=>some 0|0,true=>some 1|1,false=>some 0|1,true=>some 2
 | 2,false=>some 0|2,true=>some 3|3,false=>some 1|3,true=>some 5
 | 4,false=>some 1|4,true=>some 6|5,false=>some 2|5,true=>some 6
 | 6,false=>some 2|6,true=>some 4|7,false=>some 3|7,true=>some 4
 | 8,false=>some 3|8,true=>some 5|9,false=>some 4|9,true=>none
 | 10,false=>some 5|10,true=>none|_,false=>some 6|_,true=>none
private def zZ (o : Op (Fn 7)) :Ls (Fn 12×Bool):=
 match o with
 | none=>[(10,true),(9,true),(11,true)]
 | some f=>
  match f.1 with
  | 0=>[(0,false),(1,false),(2,false)]| 1=>[(3,false),(4,false),(0,true)]
  | 2=>[(5,false),(6,false),(1,true)]| 3=>[(7,false),(8,false),(2,true)]
  | 4=>[(9,false),(7,true),(6,true)]| 5=>[(10,false),(3,true),(8,true)]
  | _=>[(11,false),(5,true),(4,true)]
private def jw (e : ℕ) (b : Bool) :ℕ:=
 match e,b with
 | 0,false=>0|1,false=>1|2,false=>2| 3,false=>0|4,false=>1|0,true=>2
 | 5,false=>0|6,false=>1|1,true=>2| 7,false=>0|8,false=>1|2,true=>2| 9,false=>0|7,true=>1|6,true=>2
 | 10,false=>0|3,true=>1|8,true=>2| 11,false=>0|5,true=>1|4,true=>2| 10,true=>0|9,true=>1|_,_=>2
private def y3 (v : ℕ) :Ls (Fn 12×Bool):=
 match v with
 | 0=>[(0,false),(2,true),(8,true),(3,false)]| 1=>[(1,false),(0,true),(4,true),(5,false)]
 | 2=>[(2,false),(1,true),(6,true),(7,false)]| 3=>[(6,false),(5,true),(11,true),(9,false)]
 | 4=>[(8,false),(7,true),(9,true),(10,false)]| _=>[(4,false),(3,true),(10,true),(11,false)]
private def XR (e : ℕ) (b : Bool) :ℕ:=
 match e,b with
 | 0,false=>0|2,true=>1|8,true=>2|3,false=>3| 1,false=>0|0,true=>1|4,true=>2|5,false=>3
 | 2,false=>0|1,true=>1|6,true=>2|7,false=>3| 6,false=>0|5,true=>1|11,true=>2|9,false=>3
 | 8,false=>0|7,true=>1|9,true=>2|10,false=>3| 4,false=>0|3,true=>1|10,true=>2|_,_=>3
private abbrev jc :zc where
 V:=6
 E:=12
 F:=7
 faces_pos:=by omega
 euler:=by omega
 src d:=if d.2 then(z5 d.1.1).2 else(z5 d.1.1).1
 lf d:=jj d.1.1 d.2
 qF0:=zZ
 qP0 d:=jw d.1.1 d.2
 hfpos:=by
  rintro⟨⟨e,he⟩,_|_⟩<;>(rcases e with _|_|_|_|_|_|_|_|_|_|_|_|e<;>first|omega|simp[jw,jj,zZ])
 hfget:=by rintro⟨⟨e,he⟩,_|_⟩<;>(rcases e with _|_|_|_|_|_|_|_|_|_|_|_|e<;>first|omega|rfl)
 hftag:=by
  rintro(_|⟨f,hf⟩) i hi
  · rcases i with _|_|_|i<;>first|(simp[zZ] at hi;omega)|rfl
  · rcases f with _|_|_|_|_|_|_|f<;>first|(change _+7<7 at hf;omega) |
      (rcases i with _|_|_|i<;>first|(simp[zZ] at hi;omega)|rfl)
 qfd:=by
  rintro(_|⟨f,hf⟩)
  · simp[zZ]
  · rcases f with _|_|_|_|_|_|_|f<;>first|(change _+7<7 at hf;omega)|simp[zZ]
 qfn:=by
  rintro(_|⟨f,hf⟩)
  · simp[zZ]
  · rcases f with _|_|_|_|_|_|_|f<;>first|(change _+7<7 at hf;omega)|simp[zZ]
 qfc:=by
  have h3:∀ a b c:Fn 12×Bool,(if(!a.2) then(z5 a.1.1).2 else(z5 a.1.1).1)=
    (if b.2 then(z5 b.1.1).2 else(z5 b.1.1).1)->
   (if(!b.2) then(z5 b.1.1).2 else(z5 b.1.1).1)=(if c.2 then(z5 c.1.1).2 else(z5 c.1.1).1)->
   (if(!c.2) then(z5 c.1.1).2 else(z5 c.1.1).1)=(if a.2 then(z5 a.1.1).2 else(z5 a.1.1).1)->
   ∀ i (hi:i<([a,b,c]).length),
    (if(dartRev 12 ([a,b,c][i]'hi)).2 then(z5 (dartRev 12 ([a,b,c][i]'hi)).1.1).2
     else(z5 (dartRev 12 ([a,b,c][i]'hi)).1.1).1)=
    (if([a,b,c][(i+1)%([a,b,c]).length]'(An _ (Bw 2))).2
     then(z5 ([a,b,c][(i+1)%([a,b,c]).length]'(An _ (Bw 2))).1.1).2
     else(z5 ([a,b,c][(i+1)%([a,b,c]).length]'(An _ (Bw 2))).1.1).1):=by
   rintro a b c h0 h1 h2 (_|_|_|i) hi
   · exact h0
   · exact h1
   · simp only[B2,B3,A3,B0,Az,dartRev];exact h2
   · change i+3<3 at hi;omega
  rintro(_|⟨f,hf⟩)
  · exact h3 _ _ _ rfl rfl rfl
  · rcases f with _|_|_|_|_|_|_|f<;>first|(change _+7<7 at hf;omega)|exact h3 _ _ _ rfl rfl rfl
 qV0 v:=y3 v.1
 qQ0 d:=XR d.1.1 d.2
 hvpos:=by
  rintro⟨⟨e,he⟩,_|_⟩<;>(rcases e with _|_|_|_|_|_|_|_|_|_|_|_|e<;>first|omega|simp[XR,z5,y3])
 hvget:=by rintro⟨⟨e,he⟩,_|_⟩<;>(rcases e with _|_|_|_|_|_|_|_|_|_|_|_|e<;>first|omega|rfl)
 hvtag:=by
  rintro⟨v,hv⟩ i hi
  rcases v with _|_|_|_|_|_|v<;>first|omega |
    (rcases i with _|_|_|_|i<;>first|(simp[y3] at hi;omega)|rfl)
 qvd:=by
  rintro⟨v,hv⟩
  rcases v with _|_|_|_|_|_|v<;>first|omega|simp[y3]
 qvn:=by
  rintro⟨v,hv⟩
  rcases v with _|_|_|_|_|_|v<;>first|omega|simp[y3]
 qvr:=by
  let step:(Fn 12×Bool)->Op (Fn 12×Bool):=fun d=>let dp:=(d.1,!d.2)
   (zZ (jj dp.1.1 dp.2))[(jw dp.1.1 dp.2+1)% (zZ (jj dp.1.1 dp.2)).length]?
  have h4:∀ a b c d:Fn 12×Bool,step b=some a->step c=some b->step d=some c->step a=some d->
   ∀ i (hi:i<([a,b,c,d]).length),
    let dp:=dartRev 12 ([a,b,c,d][(i+1)%([a,b,c,d]).length]'(An _ (Bw 3)))
    (zZ (jj dp.1.1 dp.2))[(jw dp.1.1 dp.2+1)%
     (zZ (jj dp.1.1 dp.2)).length]'(An _ (by
      cases h:jj dp.1.1 dp.2 with
      | none=>simp[zZ]
      | some f=>rcases f with⟨q,hq⟩;rcases q with _|_|_|_|_|_|_|_<;>
       first|(change _+7<7 at hq;omega)|simp[zZ]))=
    [a,b,c,d][i]'hi:=by
   intro a b c d h0 h1 h2 h3 i hi
   have hm:step ([a,b,c,d][(i+1)%4]'(An _ (Bw 3)))=some ([a,b,c,d][i]'hi):=by
    rcases i with _|_|_|_|i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · change i+4<4 at hi;omega
   dsimp only[step] at hm ⊢
   have jW:(jw ([a,b,c,d][(i+1)%4]'(An _ (Bw 3))).1.1 (!([a,b,c,d][(i+1)%4]'(An _ (Bw 3))).2)+1)%
    (zZ (jj ([a,b,c,d][(i+1)%4]'(An _ (Bw 3))).1.1 (!([a,b,c,d][(i+1)%4]'(An _ (Bw 3))).2))).length<
    (zZ (jj ([a,b,c,d][(i+1)%4]'(An _ (Bw 3))).1.1
     (!([a,b,c,d][(i+1)%4]'(An _ (Bw 3))).2))).length:=
    An _ (by
     cases jj ([a,b,c,d][(i+1)%4]'(An _ (Bw 3))).1.1
      (!([a,b,c,d][(i+1)%4]'(An _ (Bw 3))).2) with
     | none=>simp[zZ]
     | some f=>rcases f with⟨q,hq⟩;rcases q with _|_|_|_|_|_|_|_<;>
      first|(change _+7<7 at hq;omega)|simp[zZ])
   rw[List.getElem?_eq_getElem jW] at hm;exact Au hm
  rintro⟨v,hv⟩
  rcases v with _|_|_|_|_|_|v<;>first|(change _+6<6 at hv;omega)|exact h4 _ _ _ _ (by
    dsimp only[step,jj,jw,zZ];repeat(first|rw[C9]|rw[Ca]|rw[Fin.coe_ofNat_eq_mod]);simp) (by
    dsimp only[step,jj,jw,zZ];repeat(first|rw[C9]|rw[Ca]|rw[Fin.coe_ofNat_eq_mod]);simp) (by
    dsimp only[step,jj,jw,zZ];repeat(first|rw[C9]|rw[Ca]|rw[Fin.coe_ofNat_eq_mod]);simp) (by
    dsimp only[step,jj,jw,zZ];repeat(first|rw[C9]|rw[Ca]|rw[Fin.coe_ofNat_eq_mod]);simp)
 conn:=by
  have h0:∀ v:Fn 6,Am
   (fun a b:Fn 6=>∃ d:Fn 12×Bool,(if d.2 then(z5 d.1.1).2 else(z5 d.1.1).1)=a∧
    (if !d.2 then(z5 d.1.1).2 else(z5 d.1.1).1)=b) 0 v:=by
   rintro⟨v,hv⟩
   let U6:Fn 6->Fn 6->Prop:=fun a b=>∃ d:Fn 12×Bool,(if d.2 then(z5 d.1.1).2 else(z5 d.1.1).1)=a∧
    (if !d.2 then(z5 d.1.1).2 else(z5 d.1.1).1)=b
   have step:∀{a b:Fn 6} (d:Fn 12×Bool),(if d.2 then(z5 d.1.1).2 else(z5 d.1.1).1)=a->
    (if !d.2 then(z5 d.1.1).2 else(z5 d.1.1).1)=b->
    Am U6 a b:=
    fun d h1 h2=>D6 ⟨d,h1,h2⟩
   rcases v with _|_|_|_|_|_|v
   · exact D5
   · exact step (0,false) rfl rfl
   · exact step (2,true) rfl rfl
   · exact(step (0,false) rfl rfl).trans (step (5,false) rfl rfl)
   · exact step (8,true) rfl rfl
   · exact step (3,false) rfl rfl
   · change v+6<6 at hv;omega
  intro u v;exact(yr (fun _ _ ⟨d,h1,h2⟩=>⟨(d.1,!d.2),h2,by simpa using h1⟩) (h0 u)).trans (h0 v)
private abbrev oDk :Ah:=jc.qtd
private lemma WM (b : Bool) (s : ZM 8) (t : ℕ) : (dartRelatorSlot b s t).val=
  (if b=true then s.val+t else s.val+7+(8-t%8))%8:=by
 cases b
 · dsimp[dartRelatorSlot];rw[Ef,Ef,ZMod.val_add,ZMod.val_add];have h1:((-1:ZM 8)).val=7:=rfl
   have l:(-(t:ZM 8)).val=(8-t%8)%8:=by
    rw[ZMod.neg_val];by_cases hz:(t:ZM 8)=0
    · rw[Eb hz]
      have:t%8=0:=by simpa[ZMod.val_natCast] using cA ZMod.val hz
      simp[this]
    · have:t%8≠0:=fun g=>hz ((ZMod.natCast_eq_zero_iff t 8).mpr (Nat.dvd_of_mod_eq_zero g))
      rw[Ea hz,ZMod.val_natCast];exact(Ao (by omega)).symm
   rw[h1,l];simp[Nat.add_mod]
 · dsimp[dartRelatorSlot];rw[ZMod.val_add,ZMod.val_natCast];simp[Nat.add_mod]
private def ZB (i : ZM 8) :FL 2:=
 match i.val with|2=>qf|4=>qf|7=>qf|_=>qp
private def yd (e : Fn 12) :ℕ:=
 match e.1 with
 | 0=>1|1=>3|2=>4|3=>2|4=>5|5=>2| 6=>3|7=>1|8=>3|9=>4|10=>3|_=>1
private def JB (f : Fn 7) :Bool:=
 match f.1 with|1=>false|2=>false|3=>false|_=>true
private def JA (d : Fn 12 × Bool) :ZM 8:=
 match d.1.1,d.2 with
 | 0,false=>0|0,true=>7|1,false=>1|1,true=>1| 2,false=>4|2,true=>3|3,false=>6|3,true=>7
 | 4,false=>4|4,true=>4|5,false=>6|5,true=>2| 6,false=>4|6,true=>6|7,false=>7|7,true=>5
 | 8,false=>6|8,true=>1|9,false=>1|10,false=>4|11,false=>1|_,_=>0
private lemma Xy (e : Fn 12) (f₀ f₁ : Fn 7) (t : ℕ) (ht : t < yd e)
 (z2 : oDk.leftFace (e, false) = some f₀)
 (zQ : oDk.leftFace (e, true) = some f₁) :
 dartRelatorSlot (JB f₀) (JA (e,false)) t≠dartRelatorSlot (JB f₁) (JA (e,true)) (yd e-1-t):=by
 revert ht z2 zQ;rcases e with⟨k,hk⟩
 rcases k with _|_|_|_|_|_|_|_|_|_|_|_|_<;>first|(change _+12<12 at hk;omega) |
   (intro ht z2 zQ h;
    dsimp[oDk,zc.qtd,jc,jj] at z2 zQ;
    first|(simp at zQ;done) |
     (rcases Au z2 with rfl;rcases Au zQ with rfl;
      dsimp only[yd] at ht;
      rcases t with _|_|_|_|_|_<;>first|(simp at ht;done)|(simp at ht;omega) |
        (have hv:=cA ZMod.val h;
         dsimp only[JB,JA,yd] at hv;rw[WM,WM] at hv;cases hv)))
private lemma XW (e : Fn 12) (f₀ f₁ : Fn 7) (t : ℕ) (ht : t < yd e)
 (z2 : oDk.leftFace (e, false) = some f₀)
 (zQ : oDk.leftFace (e, true) = some f₁) :
 dartRelatorLabel ZB (JB f₁) (JA (e,true)) (yd e-1-t)=
  freeLiteralInv (dartRelatorLabel ZB (JB f₀) (JA (e,false)) t):=by
 revert ht z2 zQ;rcases e with⟨k,hk⟩
 rcases k with _|_|_|_|_|_|_|_|_|_|_|_|_<;>first|(change _+12<12 at hk;omega) |
   (intro ht z2 zQ;
    dsimp[oDk,zc.qtd,jc,jj] at z2 zQ;
    first|(simp at zQ;done) |
     (rcases Au z2 with rfl;rcases Au zQ with rfl;
      dsimp only[yd] at ht;
      rcases t with _|_|_|_|_|_<;>first|(simp at ht;done)|(simp at ht;omega) |
        (dsimp only[dartRelatorLabel,freeLiteralInv,ZB,JB,JA,yd];rw[WM,WM];rfl)))
private lemma J8 : ∃ R:Ai oDk,
  R.numGens=2∧R.relLen=8∧IsPrimitiveWord R.relator∧IsPositiveWord R.relator:=by
 have ju:IsPositiveWord ZB:=by rintro⟨_|_|_|_|_|_|_|_|_,_⟩<;>first|omega|rfl
 have jE:IsPrimitiveWord ZB:=by
  refine⟨by omega,fun⟨p,hp⟩ Je=> ?_⟩;have h0:=Je 0;have h1:=Je 1;have h4:=Je 4
  rcases p with _|_|_|_|_|_|_|_|p<;>first
    | rfl|(change p+8<8 at hp;omega)
    | exact Ez (cA (fun x=>x.1.1) h0) fun g=>by first|exact Bn g|exact Bo g
    | exact Ez (cA (fun x=>x.1.1) h1) fun g=>by first|exact Bn g|exact Bo g
    | exact(Bn (cA (fun x=>x.1.1) h4)).elim
 refine⟨{
  numGens:=2,relLen:=8,relator:=ZB
  cycReduced:=⟨by omega,fun i h=>by
   have hs:=cA Prod.snd h;simp[freeLiteralInv,ju i,ju (i+1)] at hs⟩
  edgeLen:=yd
  edgeLen_pos:=by rintro⟨_|_|_|_|_|_|_|_|_|_|_|_|_,_⟩<;>first|omega|exact Bw _
  faceOrient:=JB,dartStart:=JA
  face_perimeter:=by
   rintro⟨f,hf⟩
   rw[show ∑ d∈Finset.univ.filter (fun d=>oDk.leftFace d=some ⟨f,hf⟩),
    yd d.1=((zZ (some ⟨f,hf⟩)).map (fun d=>yd d.1)).sum from zc.qfs1 jc ⟨f,hf⟩ yd]
   rcases f with _|_|_|_|_|_|_|_<;>first|(change _+7<7 at hf;omega)|rfl
  dartStart_faceNext:=fun d f ji=>by
   have Ys:oDk.faceNext d=(zZ (some f))[(jw d.1.1 d.2+1)%(zZ (some f)).length]'(
     An _ (jc.qfn (some f))):=by
    have l:jj d.1.1 d.2=some f:=ji
    change(zZ (jj d.1.1 (!!d.2)))[(jw d.1.1 (!!d.2)+1)% (zZ (jj d.1.1 (!!d.2))).length]'_=_
    simp only[Bool.not_not,l]
   rw[Ys];revert ji;rcases d with⟨⟨k,hk⟩,b⟩
   rcases k with _|_|_|_|_|_|_|_|_|_|_|_|_<;>first|(change _+12<12 at hk;omega) |
     (cases b<;>
     (intro ji;dsimp[oDk,zc.qtd,jc,jj] at ji;
      first|(simp at ji;done) |
       (rcases Au ji with rfl;apply ZMod.val_injective 8;
        simp only[jw,zZ,B2,B3,A3,Az,B0,JB,JA,yd];rfl)))
  shared_edge_label:=XW
  shared_edge_reduced:=fun e f₀ f₁ t ht h0 h1=>zY jE (Xy e f₀ f₁ t ht h0 h1)},
  rfl,rfl,jE,ju⟩
private lemma pOcP : oDk.IsOctahedralDisk∧ ∃ R:Ai oDk,
   R.numGens=2∧R.relLen=8∧IsPrimitiveWord R.relator∧IsPositiveWord R.relator:=by
 have J4:∀ v:Fn 6,oDk.vertexDegree v=4:=by
  rintro⟨v,hv⟩;rw[show oDk.vertexDegree ⟨v,hv⟩=(y3 v).length from zc.qvd1 jc ⟨v,hv⟩]
  rcases v with _|_|_|_|_|_|v<;>first|(change _+6<6 at hv;omega)|rfl
 have YE:∀ f:Fn 7,oDk.faceDegree f=3:=by
  rintro⟨f,hf⟩;rw[show oDk.faceDegree ⟨f,hf⟩=(zZ (some ⟨f,hf⟩)).length from zc.qfd1 jc ⟨f,hf⟩]
  rcases f with _|_|_|_|_|_|_|f<;>first|(change _+7<7 at hf;omega)|rfl
 have J:∀ o:Op (Fn 7),((zZ o).map jc.src).Nodup:=by
  have H:∀ a b c:Fn 6,a.1≠b.1->a.1≠c.1->b.1≠c.1->[a,b,c].Nodup:=
   fun _ _ _ h1 h2 h3=>by simp[Fin.ext_iff,h1,h2,h3]
  have C:∀(P:Fn 7->Prop),P 0->P 1->P 2->P 3->P 4->P 5->P 6->∀ x,P x:=
   fun P h0 h1 h2 h3 h4 h5 h6 ⟨k,hk⟩=>by
    rcases k with _|_|_|_|_|_|_|_<;>first|assumption|omega
  rintro(_|f)
  · exact H _ _ _ (by intro h;cases h) (by intro h;cases h) (by intro h;cases h)
  · revert f;apply C<;>exact H _ _ _ (by intro h;cases h) (by intro h;cases h) (by intro h;cases h)
 have l:∀ u v:Fn 6,u.1≠v.1->u.1+3≠v.1->v.1+3≠u.1->oDk.Adj u v:=by
  have O:∀(P:Fn 6->Prop),P 0->P 1->P 2->P 3->P 4->P 5->∀ x,P x:=fun P h0 h1 h2 h3 h4 h5 ⟨k,hk⟩=>by
    rcases k with _|_|_|_|_|_|_|_<;>first|assumption|omega
  have he:∀(e:Fn 12) (b:Bool),oDk.Adj (jc.src (e,b)) (jc.src (e,!b)):=fun e b=>⟨(e,b),rfl,rfl⟩
  intro u;revert u;apply O<;>(intro v;revert v;apply O<;>intro h1 h2 h3<;>first
   | exact Ez rfl h1|exact Ez rfl h2|exact Ez rfl h3
   | exact he 0 false|exact he 0 true|exact he 1 false|exact he 1 true
   | exact he 2 false|exact he 2 true|exact he 3 false|exact he 3 true
   | exact he 4 false|exact he 4 true|exact he 5 false|exact he 5 true
   | exact he 6 false|exact he 6 true|exact he 7 false|exact he 7 true
   | exact he 8 false|exact he 8 true|exact he 9 false|exact he 9 true
   | exact he 10 false|exact he 10 true|exact he 11 false|exact he 11 true)
 have bS:oDk.IsVertexThreeConnected:=by
  refine⟨by change 4≤6;omega,fun a b u v Uv hub hva Vo=> ?_⟩
  by_cases KF:u=v
  · exact KF▸D5
  · by_cases I:u.1+3=v.1∨v.1+3=u.1
    · have B:∀ x y:Fn 6,x.1≠y.1->x≠y:=fun _ _ h e=>h (cA Fin.val e)
      have UO:∀ w0 w1 w2:Fn 6,w0.1≠w1.1->w0.1≠w2.1->w1.1≠w2.1->
       (∀ k,(k=w0.1∨k=w1.1∨k=w2.1)->k≠u.1∧k+3≠u.1∧u.1+3≠k∧k≠v.1∧k+3≠v.1∧v.1+3≠k)->
       ∃ w:Fn 6,w≠a∧w≠b∧w.1≠u.1∧w.1+3≠u.1∧
        u.1+3≠w.1∧w.1≠v.1∧w.1+3≠v.1∧v.1+3≠w.1:=fun w0 w1 w2 p q r hm=>by
       rcases zz a b [w0] [w1] [w2]
        (by simp[B _ _ p]) (by simp[B _ _ r]) (by simp[B _ _ q]) with h|h|h
       · exact⟨w0,(h w0 (by simp)).1,(h w0 (by simp)).2,hm w0.1 (El rfl)⟩
       · exact⟨w1,(h w1 (by simp)).1,(h w1 (by simp)).2,hm w1.1 (Em (El rfl))⟩
       · exact⟨w2,(h w2 (by simp)).1,(h w2 (by simp)).2,hm w2.1 (Em (Em rfl))⟩
      have:=u.2;have:=v.2
      obtain⟨w,hwa,hwb,h1,h2,h3,h4,h5,h6⟩:=
       if h0:u.1%3=0 then UO 1 2 4 (by omega) (by omega) (by omega)
         (by rintro _ (rfl|rfl|rfl)<;>(dsimp only[Fin.isValue,Fin.val_one,Fin.val_two];omega))
       else if h1:u.1%3=1 then UO 0 2 3 (by omega) (by omega) (by omega)
         (by rintro _ (rfl|rfl|rfl)<;>(dsimp only[Fin.isValue,Fin.val_zero,Fin.val_two];omega))
       else UO 0 1 3 (by omega) (by omega) (by omega)
         (by rintro _ (rfl|rfl|rfl)<;>(dsimp only[Fin.isValue,Fin.val_zero,Fin.val_one];omega))
      exact D7 (z7 Uv hub hwa hwb (l u w h1.symm h3 h2)) (z7 hwa hwb hva Vo (l w v h4 h5 h6))
    · exact z7 Uv hub hva Vo
       (l u v (fun h=>KF (fx h)) (fun h=>I (El h))
        (fun h=>I (Em h)))
 have Q:oDk.IsOctahedralDisk:=⟨rfl,rfl,rfl,
   ⟨fun v hv=>by rw[J4 v] at hv;omega,fun v hv=>by rw[J4 v] at hv;omega,
    fun f d₁ d₂ h₁ h₂ hs=>zc.qfi1 jc (some f)
     (J (some f)) h₁ h₂ hs⟩,
   {
    loop_free:=by
     rintro⟨⟨e,he⟩,_|_⟩ h<;>(rcases e with _|_|_|_|_|_|_|_|_|_|_|_|e<;>
       first|omega|cases cA Fin.val h)
    no_parallel_edges:=fun _ _ hs hd=>by
     refine zc.qnp1 jc (fun⟨v,hv⟩=> ?_) hs hd
     have G:∀ a b c d:Fn 6,a.1≠b.1->a.1≠c.1->a.1≠d.1->b.1≠c.1->b.1≠d.1->c.1≠d.1->[a,b,c,d].Nodup:=
      fun _ _ _ _ h1 h2 h3 h4 h5 h6=>by simp[Fin.ext_iff,h1,h2,h3,h4,h5,h6]
     rcases v with _|_|_|_|_|_|v<;>first|omega |
      exact G _ _ _ _ (by intro h;cases h) (by intro h;cases h) (by intro h;cases h)
        (by intro h;cases h) (by intro h;cases h) (by intro h;cases h)
    min_degree_three:=fun v=>by rw[J4 v];omega
    simple_outer:=fun d₁ d₂ h₁ h₂ hs=>zc.qfi1 jc none (J none) h₁ h₂ hs
    three_connected:=bS},
   J4,YE,0,by
    rintro(h|⟨c,rfl,⟨⟨⟨k,hk⟩,b⟩,h1,h2⟩⟩)
    · cases h
    · revert h1 h2
      rcases k with _|_|_|_|_|_|_|_|_|_|_|_|_<;>first|(change _+12<12 at hk;omega) |
        (cases b<;>intro h1 h2<;>simp[oDk,zc.qtd,jc,jj,dartRev] at h1 h2)⟩
 exact⟨Q,J8⟩
private abbrev zD (k : ℕ) := {p:Fn (2*k+2)×Fn (2*k+2)//
  ¬((p.1.1=0∨p.1.1=2*k+1)∧(p.2.1=0∨p.2.1=2*k+1))}
private abbrev gI (k : ℕ) := {p:Fn (2*k+1)×Fn (2*k+2)//
  ¬((p.2.1=0∨p.2.1=2*k+1)∧(p.1.1=0∨p.1.1=2*k))}
private abbrev gi (k : ℕ) := {p:Fn (2*k+2)×Fn (2*k+1)//
  ¬((p.1.1=0∨p.1.1=2*k+1)∧(p.2.1=0∨p.2.1=2*k))}
private abbrev zM (k : ℕ) := (gI k⊕gi k)⊕Fn 4
private abbrev qP (k : ℕ) :=Fn (2*k+1)×Fn (2*k+1)
private def zq {k : ℕ} (hk : 1 ≤ k) (x y : ℕ) (hx : x < 2 * k + 2) (hy : y < 2 * k + 2)
 (hc : ¬ ((x = 0 ∨ x = 2 * k + 1) ∧ (y = 0 ∨ y = 2 * k + 1))) :zD k:=
 let _:=hk;⟨(⟨x,hx⟩,⟨y,hy⟩),hc⟩
private def qi {k : ℕ} (hk : 1 ≤ k) (e : zM k) :zD k×zD k:=
 match e with
 | Sum.inl (Sum.inl ⟨(i,j),h⟩)=>
  (zq hk i.1 j.1 (by dsimp only at h;omega) j.2 (by dsimp only at h;omega),
     zq hk (i.1+1) j.1 (by dsimp only at h;omega) j.2 (by dsimp only at h;omega))
 | Sum.inl (Sum.inr ⟨(i,j),h⟩)=>
  (zq hk i.1 j.1 i.2 (by dsimp only at h;omega) (by dsimp only at h;omega),
     zq hk i.1 (j.1+1) i.2 (by dsimp only at h;omega) (by dsimp only at h;omega))
 | Sum.inr c=>
  let n:=2*k+1
  match c.1 with
  | 0=>(zq hk 0 1 (by omega) (by omega) (by omega),
     zq hk 1 0 (by omega) (by omega) (by omega))
  | 1=>(zq hk (n-1) 0 (by omega) (by omega) (by omega),
     zq hk n 1 (by omega) (by omega) (by omega))
  | 2=>(zq hk n (n-1) (by omega) (by omega) (by omega),
     zq hk (n-1) n (by omega) (by omega) (by omega))
  | _=>(zq hk 1 n (by omega) (by omega) (by omega),
     zq hk 0 (n-1) (by omega) (by omega) (by omega))
private def zy {k : ℕ} (hk : 1 ≤ k) (d : zM k × Bool) :zD k:=
 if d.2 then(qi hk d.1).2 else(qi hk d.1).1
private def zK {k : ℕ} (hk : 1 ≤ k) (d : zM k × Bool) :Op (qP k):=
 match d.1,d.2 with
 | Sum.inl (Sum.inl ⟨(i,j),_⟩),false=>
  if hj:j.1<2*k+1 then some (i,⟨j.1,hj⟩) else none
 | Sum.inl (Sum.inl ⟨(i,j),_⟩),true=>
  if hj:0<j.1 then some (i,⟨j.1-1,by omega⟩) else none
 | Sum.inl (Sum.inr ⟨(i,j),_⟩),false=>
  if hi:0< i.1 then some (⟨i.1-1,by omega⟩,j) else none
 | Sum.inl (Sum.inr ⟨(i,j),_⟩),true=>
  if hi:i.1<2*k+1 then some (⟨i.1,hi⟩,j) else none
 | Sum.inr _,true=>none
 | Sum.inr c,false=>
  match c.1 with
  | 0=>some (⟨0,by omega⟩,⟨0,by omega⟩)| 1=>some (⟨2*k,by omega⟩,⟨0,by omega⟩)
  | 2=>some (⟨2*k,by omega⟩,⟨2*k,by omega⟩)| _=>some (⟨0,by omega⟩,⟨2*k,by omega⟩)
private def qe {k : ℕ} (i j : ℕ) (hi : i < 2 * k + 1) (hj : j < 2 * k + 2)
 (h : ¬ ((j = 0 ∨ j = 2 * k + 1) ∧ (i = 0 ∨ i = 2 * k))) :zM k:=
 Sum.inl (Sum.inl ⟨(⟨i,hi⟩,⟨j,hj⟩),h⟩)
private def qd {k : ℕ} (i j : ℕ) (hi : i < 2 * k + 2) (hj : j < 2 * k + 1)
 (h : ¬ ((i = 0 ∨ i = 2 * k + 1) ∧ (j = 0 ∨ j = 2 * k))) :zM k:=
 Sum.inl (Sum.inr ⟨(⟨i,hi⟩,⟨j,hj⟩),h⟩)
private def zk {k : ℕ} (hk : 1 ≤ k) (o : Op (qP k)) :Ls (zM k×Bool):=
 match o with
 | some (i,j)=>
  if h00:i.1=0∧j.1=0 then [(Sum.inr 0,false),(qd 1 0 (by omega) (by omega) (by omega),false),
      (qe 0 1 (by omega) (by omega) (by omega),true)]
  else if hn0:i.1=2*k∧j.1=0 then
   [(Sum.inr 1,false),(qe (2*k) 1 (by omega) (by omega) (by omega),true),
      (qd (2*k) 0 (by omega) (by omega) (by omega),true)]
  else if hnn:i.1=2*k∧j.1=2*k then
   [(qe (2*k) (2*k) (by omega) (by omega) (by omega),false),(Sum.inr 2,false),
      (qd (2*k) (2*k) (by omega) (by omega) (by omega),true)]
  else if GX:i.1=0∧j.1=2*k then [(qe 0 (2*k) (by omega) (by omega) (by omega),false),
      (qd 1 (2*k) (by omega) (by omega) (by omega),false),(Sum.inr 3,false)]
  else [(qe i.1 j.1 i.2 (by omega) (by omega),false),
      (qd (i.1+1) j.1 (by omega) j.2 (by omega),false),
      (qe i.1 (j.1+1) i.2 (by omega) (by omega),true),
      (qd i.1 j.1 (by omega) j.2 (by omega),true)]
 | none=>
  List.ofFn (fun t:Fn (4*(2*k))=>have _:t.1%(2*k)<2*k:=An _ (show 0<2*k by omega)
   match t.1/(2*k) with
   | 0=>if hs:t.1%(2*k)+1=2*k then(Sum.inr 0,true)
    else(qe (2*k-1-t.1%(2*k)) 0 (by omega) (by omega) (by omega),true)
   | 1=>if hs:t.1%(2*k)+1=2*k then(Sum.inr 3,true)
    else(qd 0 (1+t.1%(2*k)) (by omega) (by omega) (by omega),false)
   | 2=>if hs:t.1%(2*k)+1=2*k then(Sum.inr 2,true)
    else(qe (1+t.1%(2*k)) (2*k+1) (by omega) (by omega) (by omega),false)
   | _=>if hs:t.1%(2*k)+1=2*k then(Sum.inr 1,true)
    else(qd (2*k+1) (2*k-1-t.1%(2*k)) (by omega) (by omega) (by omega),true))
private def zF {k : ℕ} (d : zM k × Bool) :ℕ:=
 match d.1,d.2 with
 | Sum.inr c,false=>match c.1 with|0=>0|1=>0|2=>1|_=>2
 | Sum.inr c,true=>
  match c.1 with
  | 0=>2*k-1|3=>2*(2*k)-1|2=>3*(2*k)-1|_=>4*(2*k)-1
 | Sum.inl (Sum.inl ⟨(i,j),_⟩),false=>
  if j.1=2*k+1 then 2*(2*k)+(i.1-1) else 0
 | Sum.inl (Sum.inl ⟨(i,j),_⟩),true=>
  if j.1=0 then 2*k-1-i.1 else if i.1=2*k∧j.1=1 then 1 else 2
 | Sum.inl (Sum.inr ⟨(i,j),_⟩),false=>
  if i.1=0 then 2*k+(j.1-1) else 1
 | Sum.inl (Sum.inr ⟨(i,j),_⟩),true=>
  if i.1=2*k+1 then 3*(2*k)+(2*k-1-j.1)
  else if(i.1=2*k∧j.1=0)∨(i.1=2*k∧j.1=2*k) then 2 else 3
private def zH {k : ℕ} (hk : 1 ≤ k) (v : zD k) :Ls (zM k×Bool):=
 let x:=v.1.1.1;let y:=v.1.2.1;let hc:=v.2;have hx:=v.1.1.2;have hy:=v.1.2.2
 have _:¬((x=0∨x=2*k+1)∧(y=0∨y=2*k+1)):=hc
 if h1:y=0 then if hx1:x=1 then [(qe 1 0 (by omega) (by omega) (by omega),false),
      (qd 1 0 (by omega) (by omega) (by omega),false),(Sum.inr 0,true)]
  else if hxn:x=2*k then [(Sum.inr 1,false),(qd (2*k) 0 (by omega) (by omega) (by omega),false),
      (qe (2*k-1) 0 (by omega) (by omega) (by omega),true)]
  else [(qe x 0 (by omega) (by omega) (by omega),false),
      (qd x 0 (by omega) (by omega) (by omega),false),
      (qe (x-1) 0 (by omega) (by omega) (by omega),true)]
 else if h2:y=2*k+1 then if hx1:x=1 then [(qe 1 (2*k+1) (by omega) (by omega) (by omega),false),
      (Sum.inr 3,false),(qd 1 (2*k) (by omega) (by omega) (by omega),true)]
  else if hxn:x=2*k then
   [(Sum.inr 2,true),(qe (2*k-1) (2*k+1) (by omega) (by omega) (by omega),true),
      (qd (2*k) (2*k) (by omega) (by omega) (by omega),true)]
  else [(qe x (2*k+1) (by omega) (by omega) (by omega),false),
      (qe (x-1) (2*k+1) (by omega) (by omega) (by omega),true),
      (qd x (2*k) (by omega) (by omega) (by omega),true)]
 else if h3:x=0 then if hy1:y=1 then [(qe 0 1 (by omega) (by omega) (by omega),false),
      (qd 0 1 (by omega) (by omega) (by omega),false),(Sum.inr 0,false)]
  else if hyn:y=2*k then [(qe 0 (2*k) (by omega) (by omega) (by omega),false),
      (Sum.inr 3,true),(qd 0 (2*k-1) (by omega) (by omega) (by omega),true)]
  else [(qe 0 y (by omega) (by omega) (by omega),false),
      (qd 0 y (by omega) (by omega) (by omega),false),
      (qd 0 (y-1) (by omega) (by omega) (by omega),true)]
 else if h4:x=2*k+1 then if hy1:y=1 then [(qd (2*k+1) 1 (by omega) (by omega) (by omega),false),
      (qe (2*k) 1 (by omega) (by omega) (by omega),true),(Sum.inr 1,true)]
  else if hyn:y=2*k then [(Sum.inr 2,false),(qe (2*k) (2*k) (by omega) (by omega) (by omega),true),
      (qd (2*k+1) (2*k-1) (by omega) (by omega) (by omega),true)]
  else [(qd (2*k+1) y (by omega) (by omega) (by omega),false),
      (qe (2*k) y (by omega) (by omega) (by omega),true),
      (qd (2*k+1) (y-1) (by omega) (by omega) (by omega),true)]
 else [(qe x y (by omega) (by omega) (by omega),false),
     (qd x y (by omega) (by omega) (by omega),false),
     (qe (x-1) y (by omega) (by omega) (by omega),true),
     (qd x (y-1) (by omega) (by omega) (by omega),true)]
private lemma Xu (k : ℕ) (hk : 1 ≤ k) : Fintype.card (zD k)= (2*k+2)*(2*k+2)-4∧
  Fintype.card (zM k)=8*k*k+12*k∧
  Fintype.card (qP k)=(2*k+1)*(2*k+1)∧
  Fintype.card (zD k)+Fintype.card (qP k)=Fintype.card (zM k)+1:=by
 have r:∀{α :Type} [Fintype α] [DecidableEq α] (P : α ->Prop) [DecidablePred P]
  (S:Fs α),(∀ a,P a↔a∈S)->
  Fintype.card {a : α //¬P a}=Fintype.card α -S.card:=by
  intro α _ _ P _ S hiff;rw[Fintype.card_subtype_compl,Fintype.card_subtype];congr 1
  have:Finset.univ.filter P=S:=by ext a;simp[hiff a]
  rw[this]
 let n:Fn (2*k+2):=⟨2*k+1,by omega⟩;let m:Fn (2*k+1):=⟨2*k,by omega⟩
 have h4:∀{a b:ℕ} (Jk JQ:Fn a) (XL l:Fn b),Jk≠JQ->XL≠l->
  ({(Jk,XL),(Jk,l),(JQ,XL),(JQ,l)}:Fs (Fn a×Fn b)).card=4:=by
  intro a b Jk JQ XL l hx hy
  rw[Cv (by simp[hx,hy]),Cv (by simp[hx]),Cv (by simp[hy]),Finset.card_singleton]
 have o:∀{A B:ℕ} [NeZero A] [NeZero B] (a:Fn A) (b:Fn B) (x:Fn A) (y:Fn B),
  ((a.1=0∨a.1=x.1)∧(b.1=0∨b.1=y.1))↔(a,b)∈({(0,0),(0,y),(x,0),(x,y)}:Fs (Fn A×Fn B)):=by
  intro A B _ _ a b x y;have I:a.1=0↔a=0:=⟨fun h=>fx (h.trans (C9 A).symm),fun h=>by simp[h]⟩
  have Sm:a.1=x.1↔a=x:=⟨fun h=>fx h,fun h=>cA Fin.val h⟩
  have H:b.1=0↔b=0:=⟨fun h=>fx (h.trans (C9 B).symm),fun h=>by simp[h]⟩
  have G:b.1=y.1↔b=y:=⟨fun h=>fx h,fun h=>cA Fin.val h⟩;simp only[I,Sm,H,G,Be,Bd,Prod.mk.injEq]
  constructor
  · rintro⟨rfl|rfl,rfl|rfl⟩<;>simp
  · rintro(⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)<;>simp
 have hV:Fintype.card (zD k)=(2*k+2)*(2*k+2)-4:=by
  rw[r _ {(0,0),(0,n),(n,0),(n,n)} (fun p=>o p.1 p.2 n n),Cy,Cz,
   h4 0 n 0 n (by simp[n,Fin.ext_iff]) (by simp[n,Fin.ext_iff])]
 have hH:Fintype.card (gI k)=(2*k+1)*(2*k+2)-4:=by
  rw[r _ {(0,0),(0,n),(m,0),(m,n)} (fun p=>and_comm.trans (o p.1 p.2 m n)),Cy,Cz,Cz,
   h4 0 m 0 n (by simp[m,Fin.ext_iff];omega) (by simp[n,Fin.ext_iff])]
 have J:Fintype.card (gi k)=(2*k+2)*(2*k+1)-4:=by
  rw[r _ {(0,0),(0,m),(n,0),(n,m)} (fun p=>o p.1 p.2 n m),Cy,Cz,Cz,
   h4 0 n 0 m (by simp[n,Fin.ext_iff]) (by simp[m,Fin.ext_iff];omega)]
 have O:(2*k)*(2*k)=4*k*k:=by
  induction k with
  | zero=>rfl
  | succ t _=>
   calc (2*(t+1))*(2*(t+1))
    = 2*(2*((t+1)*(t+1))):=by rw[Nat.mul_assoc 2 (t+1),Nat.mul_left_comm (t+1) 2 (t+1)]
    _ = 4*(t+1)*(t+1):=by simp only[←Nat.mul_assoc]
 have C:∀ a b:ℕ,(a+b)*(a+b)=a*a+2*(a*b)+b*b:=fun a b=>by
  simp only[Nat.add_mul,Nat.mul_add,Nat.two_mul,By b a];omega
 have Q:(2*k+1)*(2*k+2)=4*k*k+6*k+2:=by
  rw[show 2*k+2=(2*k+1)+1 by omega,Nat.mul_add,Nat.mul_one,C (2*k) 1,O,Nat.mul_one]
  generalize 4*k*k=q;omega
 have hE:Fintype.card (zM k)=8*k*k+12*k:=by
  rw[Fintype.card_sum,Fintype.card_sum,hH,J,Cz,By (2*k+2) (2*k+1),Q,
   show 8*k*k=2*(4*k*k) by rw[←Nat.mul_assoc,←Nat.mul_assoc]]
  generalize 4*k*k=q;omega
 have hF:Fintype.card (qP k)=(2*k+1)*(2*k+1):=by simp[qP]
 refine⟨hV,hE,hF,?_⟩
 rw[hV,hF,hE,C (2*k) 2,C (2*k) 1,O,Nat.mul_one,show 2*(2*k*2)=8*k by omega,
  show 8*k*k=2*(4*k*k) by rw[←Nat.mul_assoc,←Nat.mul_assoc]]
 generalize 4*k*k=q;omega
private lemma Zf {k : ℕ} (hk : 1 ≤ k) (d : zM k × Bool) : ∃ h:zF d< (zk hk (zK hk d)).length,
  (zk hk (zK hk d))[zF d]'h=d:=by
 let m:=2*k
 rcases d with⟨((⟨⟨i,j⟩,h⟩|⟨⟨i,j⟩,h⟩)|⟨c,hc⟩),_|_⟩<;>first|dsimp only at h | skip
 · by_cases hj:j.1<2*k+1
   · simp only[zK,hj,↓reduceDIte,zF,show j.1≠2*k+1 by omega,↓reduceIte,zk]
     split_ifs<;>first|omega|exact⟨by simp,
      px (cA Sum.inl (cA Sum.inl (Subtype.ext (px (fx (by first|rfl|(dsimp only;omega)))
       (fx (by first|rfl|(dsimp only;omega))))))) rfl⟩
   · have VD:j.1=2*k+1:=by omega
     have o:1≤ i.1∧i.1<(2*k):=by omega
     have jW:2*(2*k)+(i.1-1)<4*(2*k):=by omega
     refine⟨by simp only[zK,lt_self_iff_false,↓reduceDIte,zF,VD,↓reduceIte,zk,B4];omega,?_⟩
     simp only[zK,lt_self_iff_false,↓reduceDIte,zF,VD,↓reduceIte,zk,B1,
      show(2*(2*k)+(i.1-1))/(2*k)=2 by rw[Bx,Bq _ _ (by omega),Bs (by omega)],
      show(2*(2*k)+(i.1-1))%(2*k)=i.1-1 by rw[Bx,Br,Ao (by omega)],
      show i.1-1+1≠(2*k) by omega,↓reduceDIte];simp only[qe,Prod.mk.injEq,Sum.inl.injEq,
       Subtype.mk.injEq,Aw,and_true];omega
 · by_cases hj:0<j.1
   · simp only[zK,hj,↓reduceDIte,zF,show j.1≠0 by omega,↓reduceIte,zk]
     split_ifs<;>first|omega|(refine⟨by simp,?_⟩;simp[qe,Fin.ext_iff];omega)
   · have VD:j.1=0:=by omega
     have o:1≤ i.1∧i.1<(2*k):=by omega
     refine⟨by simp only[zK,lt_self_iff_false,↓reduceDIte,zF,VD,↓reduceIte,zk,B4];omega,?_⟩
     simp only[zK,lt_self_iff_false,↓reduceDIte,zF,VD,↓reduceIte,zk,B1,
      Bs (show(2*k)-1-i.1<(2*k) by omega),Ao (show(2*k)-1-i.1<(2*k) by omega),
      show(2*k)-1-i.1+1≠(2*k) by omega,↓reduceDIte];simp only[qe,Prod.mk.injEq,Sum.inl.injEq,
       Subtype.mk.injEq,Aw,and_true];omega
 · by_cases hi:0< i.1
   · simp only[zK,hi,↓reduceDIte,zF,show i.1≠0 by omega,↓reduceIte,zk]
     split_ifs<;>first|omega|(refine⟨by simp,?_⟩;simp[qd,Fin.ext_iff];omega)
   · have VO:i.1=0:=by omega
     have l:1≤j.1∧j.1<(2*k):=by omega
     refine⟨by simp only[zK,lt_self_iff_false,↓reduceDIte,zF,VO,↓reduceIte,zk,B4];omega,?_⟩
     simp only[zK,lt_self_iff_false,↓reduceDIte,zF,VO,↓reduceIte,zk,B1,
      show((2*k)+(j.1-1))/(2*k)=1 by rw[Bx,Nat.add_div_right _ (by omega),Bs (by omega)],
       show((2*k)+(j.1-1))%(2*k)=j.1-1 by rw[Nat.add_mod_left,Ao (by omega)],
      show j.1-1+1≠(2*k) by omega,↓reduceDIte];simp only[qd,Prod.mk.injEq,Sum.inl.injEq,
       Sum.inr.injEq,Subtype.mk.injEq,Aw,and_true];omega
 · by_cases hi:i.1<2*k+1
   · simp only[zK,hi,↓reduceDIte,zF,show i.1≠2*k+1 by omega,↓reduceIte,zk]
     split_ifs<;>first|omega|exact⟨by simp,
      px (cA Sum.inl (cA Sum.inr (Subtype.ext (px (fx (by first|rfl|(dsimp only;omega)))
       (fx (by first|rfl|(dsimp only;omega))))))) rfl⟩
   · have VO:i.1=2*k+1:=by omega
     have l:1≤j.1∧j.1<(2*k):=by omega
     refine⟨by simp only[zK,lt_self_iff_false,↓reduceDIte,zF,VO,↓reduceIte,zk,B4];omega,?_⟩
     simp only[zK,lt_self_iff_false,↓reduceDIte,zF,VO,↓reduceIte,zk,B1,
      show(3*(2*k)+((2*k)-1-j.1))/(2*k)=3 by rw[Bx,Bq _ _ (by omega),Bs (by omega)],
      show(3*(2*k)+((2*k)-1-j.1))%(2*k)=(2*k)-1-j.1 by rw[Bx,Br,Ao (by omega)],
      show(2*k)-1-j.1+1≠(2*k) by omega,↓reduceDIte];simp only[qd,Prod.mk.injEq,Sum.inl.injEq,
       Sum.inr.injEq,Subtype.mk.injEq,Aw,and_true];omega
 · rcases c with _|_|_|_|c<;>first|omega |
    (refine⟨by simp[zK,zF,zk,show k≠0 by omega],?_⟩;
     simp[zK,zF,zk,show k≠0 by omega])
 · have RO:∀ q:ℕ,((q+1)*(2*k)-1)/(2*k)=q∧((q+1)*(2*k)-1)%(2*k)+1=2*k:=fun q=>by
    have qr:(q+1)*(2*k)-1=(2*k-1)+q*(2*k):=by rw[Nat.add_mul,one_mul];omega
    rw[qr,Bq _ _ (by omega),Bs (by omega),Br,Ao (by omega)];exact⟨by omega,by omega⟩
   have h0:=RO 0;have h1:=RO 1;have h2:=RO 2;have h3:=RO 3;simp only[zero_add,one_mul] at h0
   rcases c with _|_|_|_|c<;>first|omega |
    (refine⟨by simp[zK,zF,zk];omega,?_⟩;
     first
     | (simp only[zK,zF,zk,B1,h0.1,h0.2,↓reduceDIte];rfl)
     | (simp only[zK,zF,zk,B1,h1.1,h1.2,↓reduceDIte];rfl)
     | (simp only[zK,zF,zk,B1,h2.1,h2.2,↓reduceDIte];rfl)
     | (simp only[zK,zF,zk,B1,h3.1,h3.2,↓reduceDIte];rfl))
private lemma G9 {k : ℕ} (hk : 1 ≤ k) (o : Op (qP k)) (t : ℕ) (ht : t < (zk hk o).length) :
 zK hk ((zk hk o)[t]'ht)=o:=by
 let m:=2*k
 have XD:∀ x:ℕ,x<4*m->x/m=0∨x/m=1∨x/m=2∨x/m=3:=fun x hx=>by
  have h4:x/m<4:=Nat.div_lt_of_lt_mul (by rw[By];exact hx)
  generalize x/m=q at h4;omega
 rcases o with _|⟨i,j⟩
 · simp only[zk,B4] at ht;simp only[zk,B1];have hq:=XD t ht
   have hs:t%m<m:=An _ (show 0<2*k by omega)
   rcases hq with hq'|hq'|hq'|hq'<;>simp only[show t/(2*k)=t/m from rfl,hq']<;>
    (split_ifs<;>simp[zK,qe,qd])
 · have Zo:∀ a b c:zM k×Bool,zK hk a=some (i,j)->zK hk b=some (i,j)->zK hk c=some (i,j)->
    ∀ s (hs:s<[a,b,c].length),zK hk ([a,b,c][s]'hs)=some (i,j):=by
    intro a b c h1 h2 h3 s hs;rcases s with _|_|_|s
    · exact h1
    · exact h2
    · exact h3
    · simp at hs;omega
   have Qx:∀ a b c d:zM k×Bool,zK hk a=some (i,j)->zK hk b=some (i,j)->
    zK hk c=some (i,j)->zK hk d=some (i,j)->
    ∀ s (hs:s<[a,b,c,d].length),zK hk ([a,b,c,d][s]'hs)=some (i,j):=by
    intro a b c d h1 h2 h3 h4 s hs;rcases s with _|_|_|_|s
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · simp at hs;omega
   have WI:=i.2;have fV:=j.2
   have d0:zK hk (Sum.inr 0,false)=some (⟨0,by clear ht;omega⟩,⟨0,by clear ht;omega⟩):=rfl
   have XC:zK hk (Sum.inr 1,false)=some (⟨2*k,by clear ht;omega⟩,⟨0,by clear ht;omega⟩):=rfl
   have Xw:zK hk (Sum.inr 2,false)=some (⟨2*k,by clear ht;omega⟩,⟨2*k,by clear ht;omega⟩):=rfl
   have l:zK hk (Sum.inr 3,false)=some (⟨0,by clear ht;omega⟩,⟨2*k,by clear ht;omega⟩):=rfl
   revert ht;revert t;dsimp only[zk]
   split_ifs<;>first
    | (apply Zo<;>
       ((first|rw[d0]|rw[XC]|rw[Xw]|rw[l]|(dsimp only[zK,qe,qd];rw[Ed (by omega)]));
        first|rfl|exact cA some (px (fx (by dsimp;omega)) (fx (by dsimp;omega)))))
    | (apply Qx<;>
     (dsimp only[zK,qe,qd];first|rfl|rw[Ed (by omega)]))
private lemma ZS {k : ℕ} (hk : 1 ≤ k) (t : ℕ) (ht : t < 4 * (2 * k)) :
 zy hk (((zk hk none)[t]'(by simp only[zk,B4];exact ht)).1,
   !((zk hk none)[t]'(by simp only[zk,B4];exact ht)).2)=
   zy hk ((zk hk none)[(t+1)%(4*(2*k))]'(by
     simp only[zk,B4];exact An _ (by omega))):=by
 have J3:∀ x,zy hk (x,false)=(qi hk x).1:=fun _=>rfl
 have Qe:∀ x,zy hk (x,true)=(qi hk x).2:=fun _=>rfl
 have Wd:qi hk (Sum.inr 0)=(zq hk 0 1 (by omega) (by omega) (by omega),
    zq hk 1 0 (by omega) (by omega) (by omega)):=rfl
 have Xx:qi hk (Sum.inr 1)=(zq hk (2*k+1-1) 0 (by omega) (by omega) (by omega),
    zq hk (2*k+1) 1 (by omega) (by omega) (by omega)):=rfl
 have X5:qi hk (Sum.inr 2)=(zq hk (2*k+1) (2*k+1-1) (by omega) (by omega) (by omega),
    zq hk (2*k+1-1) (2*k+1) (by omega) (by omega) (by omega)):=rfl
 have GQ:qi hk (Sum.inr 3)=(zq hk 1 (2*k+1) (by omega) (by omega) (by omega),
    zq hk 0 (2*k+1-1) (by omega) (by omega) (by omega)):=rfl
 have r:t/(2*k)<4:=Nat.div_lt_of_lt_mul (by rw[By];exact ht)
 have hq:t/(2*k)=0∨t/(2*k)=1∨t/(2*k)=2∨t/(2*k)=3:=by generalize t/(2*k)=q at r;omega
 have B:t%(2*k)<2*k:=An _ (by omega);have RS:t=2*k*(t/(2*k))+t%(2*k):=(Bz t (2*k)).symm
 have hd:∀(a b:zM k×Bool),(zy hk (a.1,!a.2)).1.1.1=(zy hk b).1.1.1∧
    (zy hk (a.1,!a.2)).1.2.1=(zy hk b).1.2.1->
    zy hk (a.1,!a.2)=zy hk b:=
   fun _ _ ⟨h1,h2⟩=>Subtype.ext (px (fx h1) (fx h2))
 apply hd;simp only[zk,B1];have GX:0+1≠2*k:=by omega
 by_cases Xe:t%(2*k)+1=2*k
 · rcases hq with h0|h1|h2|h3
   · rw[h0] at RS;have l:(t+1)%(4*(2*k))=2*k:=by rw[show t+1=2*k by omega];exact Ao (by omega)
     have S2:2*k/(2*k)=1:=Nat.div_self (by omega);have yO:2*k%(2*k)=0:=A3 _
     simp only[h0,l,S2,yO];rw[Ed Xe,Ec GX]
     refine⟨?_,?_⟩<;>simp[zy,qi,qd,zq]
   · rw[h1] at RS
     have l:(t+1)%(4*(2*k))=2*(2*k):=by rw[show t+1=2*(2*k) by omega];exact Ao (by omega)
     have R4:2*(2*k)/(2*k)=2:=Nat.mul_div_left 2 (by omega)
     have VC:2*(2*k)%(2*k)=0:=Nat.mul_mod_left 2 (2*k);simp only[h1,l,R4,VC];rw[Ed Xe,Ec GX]
     refine⟨?_,?_⟩<;>simp[zy,qi,qe,zq]
   · rw[h2] at RS
     have l:(t+1)%(4*(2*k))=3*(2*k):=by rw[show t+1=3*(2*k) by omega];exact Ao (by omega)
     have o:3*(2*k)/(2*k)=3:=Nat.mul_div_left 3 (by omega)
     have RP:3*(2*k)%(2*k)=0:=Nat.mul_mod_left 3 (2*k);simp only[h2,l,o,RP];rw[Ed Xe,Ec GX]
     refine⟨?_,?_⟩<;>(first|(simp[zy,qi,qd,zq];done)|(simp[zy,qi,qd,zq];omega))
   · rw[h3] at RS;have l:(t+1)%(4*(2*k))=0:=by rw[show t+1=4*(2*k) by omega,A3]
     simp only[h3,l,Nat.zero_div,Nat.zero_mod];rw[Ed Xe,Ec GX]
     refine⟨?_,?_⟩<;>(first|(simp[zy,qi,qe,zq];done)|(simp[zy,qi,qe,zq];omega))
 · have l:(t+1)%(4*(2*k))=t+1:=Ao (by rcases hq with h|h|h|h<;>(rw[h] at RS;omega))
   have Kq:t+1=(t%(2*k)+1)+(t/(2*k))*(2*k):=by rw[By (t/(2*k))];omega
   have bR:(t+1)/(2*k)=t/(2*k):=by rw[Kq,Bq _ _ (by omega),Bs (by omega),Ey]
   have X4:(t+1)%(2*k)=t%(2*k)+1:=by rw[Kq,Br,Ao (by omega)]
   by_cases h2:t%(2*k)+1+1=2*k
   · rcases hq with h|h|h|h<;>
      (simp only[l,bR,X4,h];rw[Ec Xe,Ed h2];
       refine⟨?_,?_⟩<;>(first|(simp[zy,qi,qe,qd,zq];done)|(simp[zy,qi,qe,qd,zq];omega)))
   · rcases hq with h|h|h|h<;>
      (simp only[l,bR,X4,h];rw[Ec Xe,Ec h2];
       refine⟨?_,?_⟩<;>(first|(simp[zy,qi,qe,qd,zq];done)|(simp[zy,qi,qe,qd,zq];omega)))
private lemma Xg {k : ℕ} (hk : 1 ≤ k) (f : qP k) (t : ℕ) (ht : t < (zk hk (some f)).length) :
 zy hk (((zk hk (some f))[t]'ht).1,!((zk hk (some f))[t]'ht).2)=
  zy hk ((zk hk (some f))[(t+1)%(zk hk (some f)).length]'(An _ (Ei (A2 _) ht))):=by
 have J3:∀ x,zy hk (x,false)=(qi hk x).1:=fun _=>rfl
 have Qe:∀ x,zy hk (x,true)=(qi hk x).2:=fun _=>rfl
 have Wd:qi hk (Sum.inr 0)=(zq hk 0 1 (by clear ht;omega) (by clear ht;omega) (by clear ht;omega),
    zq hk 1 0 (by clear ht;omega) (by clear ht;omega) (by clear ht;omega)):=rfl
 have Xx:qi hk (Sum.inr 1)=(zq hk (2*k+1-1) 0 (by clear ht;omega) (by
                                                                   clear ht;
                                                                   omega) (by clear ht;omega),
    zq hk (2*k+1) 1 (by clear ht;omega) (by clear ht;omega) (by clear ht;omega)):=rfl
 have X5:qi hk (Sum.inr 2)=(zq hk (2*k+1) (2*k+1-1) (by clear ht;omega) (by
                                                                         clear ht;
                                                                         omega) (by clear ht;omega),
    zq hk (2*k+1-1) (2*k+1) (by clear ht;omega) (by clear ht;omega) (by clear ht;omega)):=rfl
 have GQ:qi hk (Sum.inr 3)=(zq hk 1 (2*k+1) (by clear ht;omega) (by
                                                                 clear ht;
                                                                 omega) (by clear ht;omega),
    zq hk 0 (2*k+1-1) (by clear ht;omega) (by clear ht;omega) (by clear ht;omega)):=rfl
 have l:∀ u v:zD k,u.1.1.1=v.1.1.1∧u.1.2.1=v.1.2.1->u=v:=
   fun u v ⟨h1,h2⟩=>Subtype.ext (px (fx h1) (fx h2))
 have Zo:∀ a b c:zM k×Bool,zy hk (a.1,!a.2)=zy hk b->zy hk (b.1,!b.2)=zy hk c->
    zy hk (c.1,!c.2)=zy hk a->
    ∀ s (hs:s<[a,b,c].length),zy hk (([a,b,c][s]'hs).1,!([a,b,c][s]'hs).2)=
      zy hk ([a,b,c][(s+1)% [a,b,c].length]'(An _ (by simp))):=by
   intro a b c h1 h2 h3 s hs;rcases s with _|_|_|s
   · exact h1
   · exact h2
   · simpa using h3
   · simp at hs;omega
 have Qx:∀ a b c d:zM k×Bool,zy hk (a.1,!a.2)=zy hk b->zy hk (b.1,!b.2)=zy hk c->
    zy hk (c.1,!c.2)=zy hk d->zy hk (d.1,!d.2)=zy hk a->
    ∀ s (hs:s<[a,b,c,d].length),zy hk (([a,b,c,d][s]'hs).1,!([a,b,c,d][s]'hs).2)=
      zy hk ([a,b,c,d][(s+1)% [a,b,c,d].length]'(An _ (by simp))):=by
   intro a b c d h1 h2 h3 h4 s hs;rcases s with _|_|_|_|s
   · exact h1
   · exact h2
   · exact h3
   · simpa using h4
   · simp at hs;omega
 have WI:=f.1.2;have fV:=f.2.2;have o:∀(a:zM k) (b:Bool),(a,b).1=a:=fun _ _=>rfl
 have q:∀(a:zM k) (b:Bool),(a,b).2=b:=fun _ _=>rfl;revert ht;revert t;dsimp only[zk]
 split_ifs<;>first
   | (apply Zo<;>(apply l;refine⟨?_,
     ?_⟩<;>(repeat(first|rw[o]|rw[q]|rw[A8]|rw[A9]|rw[J3]|rw[Qe]|rw[Wd]|rw[Xx]|rw[X5]|rw[GQ]);rfl)))
   | (apply Qx<;>(apply l;refine⟨?_,
     ?_⟩<;>(repeat(first|rw[o]|rw[q]|rw[A8]|rw[A9]|rw[J3]|rw[Qe]|rw[Wd]|rw[Xx]|rw[X5]|rw[GQ]);rfl)))
private lemma Rs {k : ℕ} (hk : 1 ≤ k) (v : zD k) (d : zM k × Bool) : d∈zH hk v↔zy hk d=v:=by
 have J3:∀ x,zy hk (x,false)=(qi hk x).1:=fun _=>rfl
 have Qe:∀ x,zy hk (x,true)=(qi hk x).2:=fun _=>rfl
 have Wd:qi hk (Sum.inr 0)=(zq hk 0 1 (by omega) (by omega) (by omega),
    zq hk 1 0 (by omega) (by omega) (by omega)):=rfl
 have Xx:qi hk (Sum.inr 1)=(zq hk (2*k+1-1) 0 (by omega) (by omega) (by omega),
    zq hk (2*k+1) 1 (by omega) (by omega) (by omega)):=rfl
 have X5:qi hk (Sum.inr 2)=(zq hk (2*k+1) (2*k+1-1) (by omega) (by omega) (by omega),
    zq hk (2*k+1-1) (2*k+1) (by omega) (by omega) (by omega)):=rfl
 have GQ:qi hk (Sum.inr 3)=(zq hk 1 (2*k+1) (by omega) (by omega) (by omega),
    zq hk 0 (2*k+1-1) (by omega) (by omega) (by omega)):=rfl
 constructor
 · intro hm;dsimp only[zH] at hm
   have qr:∀ x:zM k×Bool,(zy hk x).1.1.1=v.1.1.1∧(zy hk x).1.2.1=v.1.2.1->zy hk x=v:=
    fun _ ⟨h1,h2⟩=>Subtype.ext (px (fx h1) (fx h2))
   split_ifs at hm<;>
    (simp only[C1,C2,or_false] at hm;
     first
     | (rcases hm with rfl|rfl|rfl<;>(apply qr;refine⟨?_,?_⟩<;>
        (first|(simp[zy,qi,qe,qd,zq];done)|(simp[zy,qi,qe,qd,zq];omega))))
     | (rcases hm with rfl|rfl|rfl|rfl<;>(apply qr;refine⟨?_,?_⟩<;>
        (first|(simp[zy,qi,qe,qd,zq];done)|(simp[zy,qi,qe,qd,zq];omega)))))
 · rintro rfl
   have P:∀(i:Fn (2*k+1)) (j:Fn (2*k+2)) h (b:Bool) (x:zM k×Bool),
    (∃ i' j' hi' hj' h',x=(qe i' j' hi' hj' h',b)∧i.1=i'∧j.1=j')->
    ((Sum.inl (Sum.inl ⟨(i,j),h⟩),b):zM k×Bool)=x:=by
    rintro i j h b _ ⟨i',j',hi',hj',h',rfl,h1,h2⟩
    exact px (cA Sum.inl (cA Sum.inl (Subtype.ext (px (fx h1) (fx h2))))) rfl
   have Q:∀(i:Fn (2*k+2)) (j:Fn (2*k+1)) h (b:Bool) (x:zM k×Bool),
    (∃ i' j' hi' hj' h',x=(qd i' j' hi' hj' h',b)∧i.1=i'∧j.1=j')->
    ((Sum.inl (Sum.inr ⟨(i,j),h⟩),b):zM k×Bool)=x:=by
    rintro i j h b _ ⟨i',j',hi',hj',h',rfl,h1,h2⟩
    exact px (cA Sum.inl (cA Sum.inr (Subtype.ext (px (fx h1) (fx h2))))) rfl
   have Qm:∀{α :Type} (d : α) (l:Ls α),(match l with
     | [a,b,c]=>d=a∨d=b∨d=c| [a,b,c,e]=>d=a∨d=b∨d=c∨d=e
     | _=>d∈l)->d∈l:=by
    intro α d l H;rcases l with _|⟨a,_|⟨b,_|⟨c,_|⟨e,_|_⟩⟩⟩⟩<;>
     first|exact H|(simpa only[C1,C2,or_false,or_assoc] using H)
   rcases d with⟨((⟨⟨i,j⟩,h⟩|⟨⟨i,j⟩,h⟩)|⟨c,hc⟩),b⟩
   · have WI:=i.2;have fV:=j.2
     have G:∀ i' j' a' b' O (b:Bool),i.1=i'->j.1=j'->
      ((Sum.inl (Sum.inl ⟨(i,j),h⟩),b):zM k×Bool)=(qe i' j' a' b' O,b):=
      fun _ _ _ _ _ _ e1 e2=>P _ _ _ _ _ ⟨_,_,_,_,_,rfl,e1,e2⟩
     have _:¬((j.1=0∨j.1=2*k+1)∧(i.1=0∨i.1=2*k)):=h
     have UO:∀(v:zD k) (b':Bool),v.1.1.1=(if b'=true then i.1+1 else i.1)->v.1.2.1=j.1->
      (Sum.inl (Sum.inl ⟨(i,j),h⟩),b')∈zH hk v:=by
      intro v b' o r;have _:¬((v.1.1.1=0∨v.1.1.1=2*k+1)∧(v.1.2.1=0∨v.1.2.1=2*k+1)):=v.2
      have Wx:b'=false∨b'=true:=by cases b'<;>simp
      dsimp only[zH]
      by_cases c1:v.1.2.1=0
      · rw[Ed c1];split_ifs<;>rcases Wx with rfl|rfl<;>simp only[Bool.false_eq_true,
         ↓reduceIte] at o r<;>first|omega |
         (simp only[C1];first
          | exact El (G _ _ _ _ _ _ (by omega) (by omega))
          | exact Em (Em (El (G _ _ _ _ _ _ (by omega) (by omega)))))
      · by_cases c2:v.1.2.1=2*k+1
        · rw[Ec c1,Ed c2];split_ifs<;>rcases Wx with rfl|rfl<;>simp only[Bool.false_eq_true,
           ↓reduceIte] at o r<;>first|omega |
           (simp only[C1];first
            | exact El (G _ _ _ _ _ _ (by omega) (by omega))
            | exact Em (El (G _ _ _ _ _ _ (by omega) (by omega))))
        · by_cases c3:v.1.1.1=0
          · rw[Ec c1,Ec c2,Ed c3];split_ifs<;>rcases Wx with rfl|rfl<;>simp only[Bool.false_eq_true,
             ↓reduceIte] at o r<;>first|omega |
             exact List.mem_cons.mpr (El (G _ _ _ _ _ _ (by omega) (by omega)))
          · by_cases c4:v.1.1.1=2*k+1
            · rw[Ec c1,Ec c2,Ec c3,
               Ed c4];split_ifs<;>rcases Wx with rfl|rfl<;>simp only[Bool.false_eq_true,
                ↓reduceIte] at o r<;>first|omega |
               exact List.Mem.tail _ (List.mem_cons.mpr (El (G _ _ _ _ _ _ (by omega) (by omega))))
            · rw[Ec c1,Ec c2,Ec c3,Ec c4]
              rcases Wx with rfl|rfl<;>simp only[Bool.false_eq_true,↓reduceIte] at o r<;>(first
                | exact List.mem_cons.mpr (El (G _ _ _ _ _ _ (by omega) (by omega)))
                | exact List.Mem.tail _ (List.Mem.tail _ (List.mem_cons.mpr (El (G _ _ _ _ _ _ (by
                  omega) (by omega))))))
     cases b
     · rw[J3];exact UO _ false rfl rfl
     · rw[Qe];exact UO _ true rfl rfl
   · have WI:=i.2;have fV:=j.2
     have I:∀ i' j' a' b' O (b:Bool),i.1=i'->j.1=j'->
      ((Sum.inl (Sum.inr ⟨(i,j),h⟩),b):zM k×Bool)=(qd i' j' a' b' O,b):=
      fun _ _ _ _ _ _ e1 e2=>Q _ _ _ _ _ ⟨_,_,_,_,_,rfl,e1,e2⟩
     have _:¬((i.1=0∨i.1=2*k+1)∧(j.1=0∨j.1=2*k)):=h
     have UO:∀(v:zD k) (b':Bool),v.1.1.1=i.1->v.1.2.1=(if b'=true then j.1+1 else j.1)->
      (Sum.inl (Sum.inr ⟨(i,j),h⟩),b')∈zH hk v:=by
      intro v b' o r;have _:¬((v.1.1.1=0∨v.1.1.1=2*k+1)∧(v.1.2.1=0∨v.1.2.1=2*k+1)):=v.2
      have Wx:b'=false∨b'=true:=by cases b'<;>simp
      dsimp only[zH]
      by_cases c1:v.1.2.1=0
      · rw[Ed c1];split_ifs<;>rcases Wx with rfl|rfl<;>simp only[Bool.false_eq_true,
         ↓reduceIte] at o r<;>first|omega |
         exact List.Mem.tail _ (List.mem_cons.mpr (El (I _ _ _ _ _ _ (by omega) (by omega))))
      · by_cases c2:v.1.2.1=2*k+1
        · rw[Ec c1,Ed c2];split_ifs<;>rcases Wx with rfl|rfl<;>simp only[Bool.false_eq_true,
           ↓reduceIte] at o r<;>first|omega |
           exact List.Mem.tail _ (List.Mem.tail _ (List.mem_cons.mpr (El (I _ _ _ _ _ _ (by omega)
            (by omega)))))
        · by_cases c3:v.1.1.1=0
          · rw[Ec c1,Ec c2,Ed c3];split_ifs<;>rcases Wx with rfl|rfl<;>simp only[Bool.false_eq_true,
             ↓reduceIte] at o r<;>first|omega |
             (simp only[C1];first
              | exact Em (El (I _ _ _ _ _ _ (by omega) (by omega)))
              | exact Em (Em (El (I _ _ _ _ _ _ (by omega) (by omega)))))
          · by_cases c4:v.1.1.1=2*k+1
            · rw[Ec c1,Ec c2,Ec c3,
               Ed c4];split_ifs<;>rcases Wx with rfl|rfl<;>simp only[Bool.false_eq_true,
                ↓reduceIte] at o r<;>first|omega |
               (simp only[C1];first
                | exact El (I _ _ _ _ _ _ (by omega) (by omega))
                | exact Em (Em (El (I _ _ _ _ _ _ (by omega) (by omega)))))
            · rw[Ec c1,Ec c2,Ec c3,Ec c4]
              rcases Wx with rfl|rfl<;>simp only[Bool.false_eq_true,↓reduceIte] at o r<;>(first
                | exact List.Mem.tail _ (List.mem_cons.mpr (El (I _ _ _ _ _ _ (by omega) (by
                  omega))))
                | exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons.mpr (El (I
                  _ _ _ _ _ _ (by omega) (by omega)))))))
     cases b
     · rw[J3];exact UO _ false rfl rfl
     · rw[Qe];exact UO _ true rfl rfl
   · have RQ:∀(n:ℕ) (hn:n<4) (y:Fn 4),n=y.1->(⟨n,hn⟩:Fn 4)=y:=fun _ _ _ e=>fx e
     have S:∀(O:Fn 4) (b':Bool),(Sum.inr O,b')∈zH hk (zy hk (Sum.inr O,b')):=by
      intro O b'
      have J:∀{B:Fn 4} {C:Bool} {v:zD k},zy hk (Sum.inr B,C)=v->(Sum.inr B,C)∈zH hk v->
       (Sum.inr B,C)∈zH hk (zy hk (Sum.inr B,C)):=by rintro _ _ _ rfl h;exact h
      rcases O with⟨q,hq⟩
      rcases q with _|_|_|_|q
      · have:(⟨0,hq⟩:Fn 4)=0:=rfl;rw[this];cases b'
        · refine J ((J3 _).trans (cA Prod.fst Wd)) ?_;dsimp only[zH]
          rw[Ec (by simp only[zq];omega),Ec (by simp only[zq];omega),Ed (by rfl),Ed (by rfl)];simp
        · refine J ((Qe _).trans (cA Prod.snd Wd)) ?_;dsimp only[zH]
          rw[Ed (by rfl),Ed (by rfl)];simp
      · have:(⟨1,hq⟩:Fn 4)=1:=rfl;rw[this];cases b'
        · refine J ((J3 _).trans (cA Prod.fst Xx)) ?_;dsimp only[zH]
          rw[Ed (by rfl),Ec (by simp only[zq];omega),Ed (by dsimp only[zq];omega)];simp
        · refine J ((Qe _).trans (cA Prod.snd Xx)) ?_;dsimp only[zH]
          rw[Ec (by simp only[zq];omega),Ec (by simp only[zq];omega),Ec (by simp only[zq];omega),
              Ed (by rfl),Ed (by rfl)];simp
      · have:(⟨2,hq⟩:Fn 4)=2:=rfl;rw[this];cases b'
        · refine J ((J3 _).trans (cA Prod.fst X5)) ?_;dsimp only[zH]
          rw[Ec (by simp only[zq];omega),Ec (by simp only[zq];omega),Ec (by simp only[zq];omega),
              Ed (by rfl),Ec (by simp only[zq];omega),Ed (by dsimp only[zq];omega)];simp
        · refine J ((Qe _).trans (cA Prod.snd X5)) ?_;dsimp only[zH]
          rw[Ec (by simp only[zq];omega),Ed (by rfl),Ec (by simp only[zq];omega),
              Ed (by dsimp only[zq];omega)];simp
      · have:(⟨3,hq⟩:Fn 4)=3:=rfl;rw[this];cases b'
        · refine J ((J3 _).trans (cA Prod.fst GQ)) ?_;dsimp only[zH]
          rw[Ec (by simp only[zq];omega),Ed (by rfl),Ed (by rfl)];simp
        · refine J ((Qe _).trans (cA Prod.snd GQ)) ?_;dsimp only[zH]
          rw[Ec (by simp only[zq];omega),Ec (by simp only[zq];omega),Ed (by rfl),
              Ec (by simp only[zq];omega),Ed (by dsimp only[zq];omega)];simp
      · change q+4<4 at hq;omega
     exact S ⟨c,hc⟩ b
private lemma Wa {k : ℕ} (hk : 1 ≤ k) (v : zD k) :
 ((zH hk v).map (fun d=>zy hk (d.1,!d.2))).Nodup:=by
 have gQ:¬((v.1.1.1=0∨v.1.1.1=2*k+1)∧(v.1.2.1=0∨v.1.2.1=2*k+1)):=v.2;have l:=v.1.1.2;have o:=v.1.2.2
 apply List.Nodup.of_map (fun u:zD k=>(u.1.1.1,u.1.2.1));rw[C4];dsimp only[zH]
 split_ifs<;>first|(simp[zy,qi,qe,qd,zq];done)|(simp[zy,qi,qe,qd,zq];omega)
private lemma XN {k : ℕ} (hk : 1 ≤ k) (qfn : ∀ o : Op (qP k), 0 < (zk hk o).length) :
 (∀ a b c:zM k×Bool,
  (zk hk (zK hk (b.1,!b.2)))[(zF (b.1,!b.2)+1)%(zk hk (zK hk (b.1,!b.2))).length]? =some a->
  (zk hk (zK hk (c.1,!c.2)))[(zF (c.1,!c.2)+1)%(zk hk (zK hk (c.1,!c.2))).length]? =some b->
  (zk hk (zK hk (a.1,!a.2)))[(zF (a.1,!a.2)+1)%(zk hk (zK hk (a.1,!a.2))).length]? =some c->
  ∀ i (hi:i<[a,b,c].length),let dp:=(([a,b,c][(i+1)% [a,b,c].length]'(An _ (by simp))).1,
     !([a,b,c][(i+1)% [a,b,c].length]'(An _ (by simp))).2)
   (zk hk (zK hk dp))[(zF dp+1)%(zk hk (zK hk dp)).length]'(An _ (qfn _))=[a,b,c][i]'hi)∧
 (∀ a b c d:zM k×Bool,
  (zk hk (zK hk (b.1,!b.2)))[(zF (b.1,!b.2)+1)%(zk hk (zK hk (b.1,!b.2))).length]? =some a->
  (zk hk (zK hk (c.1,!c.2)))[(zF (c.1,!c.2)+1)%(zk hk (zK hk (c.1,!c.2))).length]? =some b->
  (zk hk (zK hk (d.1,!d.2)))[(zF (d.1,!d.2)+1)%(zk hk (zK hk (d.1,!d.2))).length]? =some c->
  (zk hk (zK hk (a.1,!a.2)))[(zF (a.1,!a.2)+1)%(zk hk (zK hk (a.1,!a.2))).length]? =some d->
  ∀ i (hi:i<[a,b,c,d].length),let dp:=(([a,b,c,d][(i+1)% [a,b,c,d].length]'(An _ (by simp))).1,
     !([a,b,c,d][(i+1)% [a,b,c,d].length]'(An _ (by simp))).2)
   (zk hk (zK hk dp))[(zF dp+1)%(zk hk (zK hk dp)).length]'(An _ (qfn _))=[a,b,c,d][i]'hi):=by
 have Qe:∀ a b:zM k×Bool,(zk hk (zK hk (b.1,!b.2)))[(zF (b.1,!b.2)+1)%
   (zk hk (zK hk (b.1,!b.2))).length]? =some a->
  (zk hk (zK hk (b.1,!b.2)))[(zF (b.1,!b.2)+1)%
   (zk hk (zK hk (b.1,!b.2))).length]'(An _ (qfn _))=a:=by
  intro a b h;rw[List.getElem?_eq_getElem (An _ (qfn _))] at h;exact Au h
 refine⟨fun a b c h1 h2 h3 i hi=> ?_,fun a b c d h1 h2 h3 h4 i hi=> ?_⟩
 · rcases i with _|_|_|i
   · exact Qe a b h1
   · exact Qe b c h2
   · simpa using Qe c a h3
   · simp at hi;omega
 · rcases i with _|_|_|_|i
   · exact Qe a b h1
   · exact Qe b c h2
   · exact Qe c d h3
   · simpa using Qe d a h4
   · simp at hi;omega
private lemma Yk {k : ℕ} (hk : 1 ≤ k) (p q r : ℕ) (hq : q < 4) (hr : r < 2 * k)
 (hp : (p + 1) % (4 * (2 * k)) = q * (2 * k) + r) (a : zM k × Bool)
 (ha : (match q with
  | 0 => if hs : r + 1 = 2 * k then (Sum.inr 0, true)
   else (qe (2 * k - 1 - r) 0 (by omega) (by omega) (by omega), true)
  | 1 => if hs : r + 1 = 2 * k then (Sum.inr 3, true)
   else (qd 0 (1 + r) (by omega) (by omega) (by omega), false)
  | 2 => if hs : r + 1 = 2 * k then (Sum.inr 2, true)
   else (qe (1 + r) (2 * k + 1) (by omega) (by omega) (by omega), false)
  | _ => if hs : r + 1 = 2 * k then (Sum.inr 1, true)
   else (qd (2 * k + 1) (2 * k - 1 - r) (by omega) (by omega) (by omega), true)) = a) :
 (zk hk none)[(p+1)%(zk hk none).length]? =some a:=by
 have qr:q*(2*k)+r=r+q*(2*k):=Bx _ _
 have hd:(q*(2*k)+r)/(2*k)=q:=by rw[qr,Bq _ _ (by omega),Bs hr,Ey]
 have hm:(q*(2*k)+r)%(2*k)=r:=by rw[qr,Br,Ao hr]
 dsimp only[zk];rw[B4,hp]
 have jW:q*(2*k)+r<4*(2*k):=by rcases q with _|_|_|_|_<;>omega
 rw[List.getElem?_eq_getElem (by rw[B4];exact jW),B1]
 apply cA some;dsimp only;simp only[hd,hm]
 rcases q with _|_|_|_<;>exact ha
private lemma yU {k : ℕ} (hk : 1 ≤ k) (i j : Fn (2 * k + 1)) (p : ℕ) (a : zM k × Bool)
 (h00 : i.1 = 0 → j.1 = 0 → ([(Sum.inr 0, false), (qd 1 0 (by omega) (by omega) (by omega), false),
    (qe 0 1 (by omega) (by omega) (by omega), true)])[(p + 1) % 3]? = some a)
 (hn0 : i.1 = 2 * k → j.1 = 0 →
  ([(Sum.inr 1, false), (qe (2 * k) 1 (by omega) (by omega) (by omega), true),
    (qd (2 * k) 0 (by omega) (by omega) (by omega), true)])[(p + 1) % 3]? = some a)
 (hnn : i.1 = 2 * k → j.1 = 2 * k →
  ([(qe (2 * k) (2 * k) (by omega) (by omega) (by omega), false), (Sum.inr 2, false),
    (qd (2 * k) (2 * k) (by omega) (by omega) (by omega), true)])[(p + 1) % 3]? = some a)
 (GX : i.1 = 0 → j.1 = 2 * k → ([(qe 0 (2 * k) (by omega) (by omega) (by omega), false),
    (qd 1 (2 * k) (by omega) (by omega) (by omega), false),
    (Sum.inr 3, false)])[(p + 1) % 3]? = some a)
 (l : ∀ (_ : i.1 ≠ 0 ∨ j.1 ≠ 0) (_ : i.1 ≠ 2 * k ∨ j.1 ≠ 0)
  (_ : i.1 ≠ 2 * k ∨ j.1 ≠ 2 * k) (_ : i.1 ≠ 0 ∨ j.1 ≠ 2 * k),
  ([(qe i.1 j.1 i.2 (by have := j.2; omega) (by omega), false),
    (qd (i.1 + 1) j.1 (by have := i.2; omega) j.2 (by omega), false),
    (qe i.1 (j.1 + 1) i.2 (by have := j.2; omega) (by omega), true),
    (qd i.1 j.1 (by have := i.2; omega) j.2 (by omega), true)])[(p + 1) % 4]? = some a) :
 (zk hk (some (i,j)))[(p+1)%(zk hk (some (i,j))).length]? =some a:=by
 dsimp only[zk]
 by_cases c1:i.1=0∧j.1=0
 · rw[Ed c1];exact h00 c1.1 c1.2
 · rw[Ec c1];by_cases c2:i.1=2*k∧j.1=0
   · rw[Ed c2];exact hn0 c2.1 c2.2
   · rw[Ec c2];by_cases c3:i.1=2*k∧j.1=2*k
     · rw[Ed c3];exact hnn c3.1 c3.2
     · rw[Ec c3];by_cases c4:i.1=0∧j.1=2*k
       · rw[Ed c4];exact GX c4.1 c4.2
       · rw[Ec c4];exact l (by omega) (by omega) (by omega) (by omega)
private lemma UF {α : Type} (a b c : α) :([a,b,c])[(0+1)%3]? =some b:=rfl
private lemma Uc {α : Type} (a b c : α) :([a,b,c])[(1+1)%3]? =some c:=rfl
private lemma K1 {α : Type} (a b c : α) :([a,b,c])[(2+1)%3]? =some a:=by simp
private lemma bg {α : Type} (a b c d : α) :([a,b,c,d])[(0+1)%4]? =some b:=rfl
private lemma RT {α : Type} (a b c d : α) :([a,b,c,d])[(1+1)%4]? =some c:=rfl
private lemma SX {α : Type} (a b c d : α) :([a,b,c,d])[(2+1)%4]? =some d:=rfl
private lemma bf {α : Type} (a b c d : α) :([a,b,c,d])[(3+1)%4]? =some a:=by simp
private lemma q8 {k : ℕ} (hk : 1 ≤ k) (qfn : ∀ o : Op (qP k), 0 < (zk hk o).length)
 (qvn : ∀ v : zD k, 0 < (zH hk v).length)
 (v : zD k) (l : Ls (zM k × Bool))
 (H : ∀ i (hi : i < l.length),let dp := ((l[(i + 1) % l.length]'(An _ (Ei (A2 _) hi))).1,
   !(l[(i + 1) % l.length]'(An _ (Ei (A2 _) hi))).2)
  (zk hk (zK hk dp))[(zF dp + 1) % (zk hk (zK hk dp)).length]'(An _ (qfn _)) = l[i]'hi)
 (hl : zH hk v = l) (i : ℕ) (hi : i < (zH hk v).length) :
 let dp:=(((zH hk v)[(i+1)%(zH hk v).length]'(An _ (qvn v))).1,
  !((zH hk v)[(i+1)%(zH hk v).length]'(An _ (qvn v))).2)
 (zk hk (zK hk dp))[(zF dp+1)%(zk hk (zK hk dp)).length]'(An _ (qfn _))=(zH hk v)[i]'hi:=by
 subst hl;exact H i hi
private lemma Yn {k : ℕ} (yw VU : ℕ) (j3 WH Jy) (Qh VN : ℕ) (yu Q5 Ju)
 (h₁ : yw = Qh) (h₂ : VU = VN) :qe (k:=k) yw VU j3 WH Jy=qe Qh VN yu Q5 Ju:=by
 subst h₁;subst h₂;rfl
private lemma Yl {k : ℕ} (yw VU : ℕ) (j3 WH Jy) (Qh VN : ℕ) (yu Q5 Ju)
 (h₁ : yw = Qh) (h₂ : VU = VN) :qd (k:=k) yw VU j3 WH Jy=qd Qh VN yu Q5 Ju:=by
 subst h₁;subst h₂;rfl
private lemma br {k : ℕ} (p q r : ℕ) (e : p + 1 = q * (2 * k) + r)
 (h : q * (2 * k) + r < 4 * (2 * k)) :(p+1)%(4*(2*k))=q*(2*k)+r:=
 e.symm▸Ao h
private lemma Xd {k : ℕ} (hk : 1 ≤ k) (i j : ℕ) (hi : i < 2 * k + 1) (hj : j < 2 * k + 2) (h : ¬((j
 = 0 ∨ j = 2 * k + 1) ∧ (i = 0 ∨ i = 2 * k))) (hj' : j < 2 * k + 1)
 (a : zM k × Bool)
 (ha : (if _ : i = 2 * k ∧ j = 2 * k then (Sum.inr 2, false)
  else (qd (i + 1) j (by omega) hj' (by omega), false)) = a) :
 (zk hk (zK hk (qe i j hi hj h,false)))[(zF (qe i j hi hj h,false)+1)%
  (zk hk (zK hk (qe i j hi hj h,false))).length]? =some a:=by
 subst ha;dsimp only[zK,zF,qe,qd];rw[Ed hj',Ea (by omega)]
 refine yU hk _ _ _ _ (fun _ _=> ?_) (fun _ _=> ?_) (fun _ _=> ?_) (fun _ _=> ?_) fun p q r s=> ?_
 all_goals(dsimp only at*;first|omega|(exfalso;simp at*;done)|(split_ifs<;>first
   | omega|(exfalso;first|(simp at*;done)|(simp at*;omega))
   | ((first|rw[UF]|rw[bg]);
      first|done|exact cA some (px (Yl _ _ _ _ _ _ _ _ _ _ (by omega) (by omega)) rfl))))
private lemma Z3 {k : ℕ} (hk : 1 ≤ k) (i j : ℕ) (hi : i < 2 * k + 1) (hj : j < 2 * k + 2) (h : ¬((j
 = 0 ∨ j = 2 * k + 1) ∧ (i = 0 ∨ i = 2 * k))) (hj' : 0 < j)
 (a : zM k × Bool)
 (ha : (if _ : i = 0 ∧ j = 1 then (Sum.inr 0, false)
  else (qd i (j - 1) (by omega) (by omega) (by omega), true)) = a) :
 (zk hk (zK hk (qe i j hi hj h,true)))[(zF (qe i j hi hj h,true)+1)%
  (zk hk (zK hk (qe i j hi hj h,true))).length]? =some a:=by
 subst ha;dsimp only[zK,zF,qe,qd];rw[Ed hj',Ea (by omega)]
 refine yU hk _ _ _ _ (fun _ _=> ?_) (fun _ _=> ?_) (fun _ _=> ?_) (fun _ _=> ?_) fun p q r s=> ?_
 all_goals(dsimp only at*;first|omega|(exfalso;simp at*;done)|(split_ifs<;>first
   | omega|(exfalso;first|(simp at*;done)|(simp at*;omega))
   | ((first|rw[UF]|rw[Uc]|rw[K1]|rw[SX]);
      first|done|exact cA some (px (Yl _ _ _ _ _ _ _ _ _ _ (by omega) (by omega)) rfl))))
private lemma Xk {k : ℕ} (hk : 1 ≤ k) (i j : ℕ) (hi : i < 2 * k + 2) (hj : j < 2 * k + 1) (h : ¬((i
 = 0 ∨ i = 2 * k + 1) ∧ (j = 0 ∨ j = 2 * k))) (hi' : 0 < i)
 (a : zM k × Bool)
 (ha : (if _ : i = 1 ∧ j = 2 * k then (Sum.inr 3, false)
  else (qe (i - 1) (j + 1) (by omega) (by omega) (by omega), true)) = a) :
 (zk hk (zK hk (qd i j hi hj h,false)))[(zF (qd i j hi hj h,false)+1)%
  (zk hk (zK hk (qd i j hi hj h,false))).length]? =some a:=by
 subst ha;dsimp only[zK,zF,qe,qd];rw[Ed hi',Ea (by omega)]
 refine yU hk _ _ _ _ (fun _ _=> ?_) (fun _ _=> ?_) (fun _ _=> ?_) (fun _ _=> ?_) fun p q r s=> ?_
 all_goals(dsimp only at*;first|omega|(exfalso;simp at*;done)|(split_ifs<;>first
   | omega|(exfalso;first|(simp at*;done)|(simp at*;omega))
   | ((first|rw[Uc]|rw[RT]);
      first|done|exact cA some (px (Yn _ _ _ _ _ _ _ _ _ _ (by omega) (by omega)) rfl))))
private lemma ZT {k : ℕ} (hk : 1 ≤ k) (i j : ℕ) (hi : i < 2 * k + 2) (hj : j < 2 * k + 1) (h : ¬((i
 = 0 ∨ i = 2 * k + 1) ∧ (j = 0 ∨ j = 2 * k))) (hi' : i < 2 * k + 1)
 (a : zM k × Bool)
 (ha : (if _ : i = 2 * k ∧ j = 0 then (Sum.inr 1, false)
  else (qe i j hi' (by omega) (by omega), false)) = a) :
 (zk hk (zK hk (qd i j hi hj h,true)))[(zF (qd i j hi hj h,true)+1)%
  (zk hk (zK hk (qd i j hi hj h,true))).length]? =some a:=by
 subst ha;dsimp only[zK,zF,qe,qd];rw[Ed hi',Ea (by omega)]
 refine yU hk _ _ _ _ (fun _ _=> ?_) (fun _ _=> ?_) (fun _ _=> ?_) (fun _ _=> ?_) fun p q r s=> ?_
 all_goals(dsimp only at*;first|omega|(exfalso;simp at*;done)|(split_ifs<;>first
   | omega|(exfalso;first|(simp at*;done)|(simp at*;omega))
   | ((first|rw[UF]|rw[Uc]|rw[K1]|rw[bf]);
      first|done|exact cA some (px (Yn _ _ _ _ _ _ _ _ _ _ (by omega) (by omega)) rfl))))
private lemma Gj {k : ℕ} (hk : 1 ≤ k) (qfn : ∀ o : Op (qP k), 0 < (zk hk o).length)
 (qvn : ∀ v : zD k, 0 < (zH hk v).length)
 (v : zD k) (i : ℕ) (hi : i < (zH hk v).length) :
 let dp:=(((zH hk v)[(i+1)%(zH hk v).length]'(An _ (qvn v))).1,
  !((zH hk v)[(i+1)%(zH hk v).length]'(An _ (qvn v))).2)
 (zk hk (zK hk dp))[(zF dp+1)%(zk hk (zK hk dp)).length]'(An _ (qfn _))=(zH hk v)[i]'hi:=by
 obtain⟨B,C⟩:=XN hk qfn;have hx:=v.1.1.2;have hy:=v.1.2.2;have VK:=v.2
 have l:∀(p q r:ℕ) (hq:q<4) (hr:r<2*k),p+1=q*(2*k)+r->∀ a,(match q with
   | 0=>if hs:r+1=2*k then(Sum.inr 0,true) else(qe (2*k-1-r) 0 (by omega) (by omega) (by omega),
     true)
   | 1=>if hs:r+1=2*k then(Sum.inr 3,true) else(qd 0 (1+r) (by omega) (by omega) (by omega),false)
   | 2=>if hs:r+1=2*k then(Sum.inr 2,true) else(qe (1+r) (2*k+1) (by omega) (by omega) (by omega),
     false)
   | _=>if hs:r+1=2*k then(Sum.inr 1,
     true) else(qd (2*k+1) (2*k-1-r) (by omega) (by omega) (by omega),true))=a->
  (zk hk none)[(p+1)%(zk hk none).length]? =some a:=
  fun p q r hq hr he=>by
   have jW:q*(2*k)+r<4*(2*k):=by rcases q with _|_|_|_|_<;>omega
   rcases q with _|_|_|_|_<;>first|omega |exact Yk hk p _ r hq hr (br p _ r he jW)
 by_cases h1:v.1.2.1=0
 · have _:1≤v.1.1.1∧v.1.1.1≤2*k:=
    ⟨by by_contra h;exact VK ⟨El (by omega),El h1⟩,by by_contra h;exact VK ⟨Em (by omega),El h1⟩⟩
   rcases(by omega:v.1.1.1=1∨(v.1.1.1≠1∧v.1.1.1=2*k)∨(v.1.1.1≠1∧v.1.1.1≠2*k)) with ha|⟨ha,hb⟩|⟨ha,
    hb⟩<;>
     (first
      | refine q8 hk qfn qvn v _ ?_ (by conv_lhs=>dsimp only[zH];rw[Ed h1,Ed ha]) i hi
      | refine q8 hk qfn qvn v _ ?_ (by conv_lhs=>dsimp only[zH];rw[Ed h1,Ec ha,Ed hb]) i hi
      | refine q8 hk qfn qvn v _ ?_ (by conv_lhs=>dsimp only[zH];rw[Ed h1,Ec ha,Ec hb]) i hi)<;>
    (apply B<;>(repeat(first|rw[A8]|rw[A9]);first
     | (refine ZT hk _ _ _ _ _ (by omega) _ ?_;split_ifs<;>first|omega|rfl)
     | (refine Xd hk _ _ _ _ _ (by omega) _ ?_;rw[Ec (by omega)];
        exact px (Yl _ _ _ _ _ _ _ _ _ _ (by omega) rfl) rfl)
     | (dsimp only[zK,zF];simp only[show(0:Fn 4).1=0 from rfl];dsimp only[zk];rw[Ed ⟨rfl,rfl⟩];rfl)
     | (dsimp only[zK,zF];simp only[show(1:Fn 4).1=1 from rfl];
        refine Yk hk _ 0 0 (by omega) (by omega) (by rw[show 4*(2*k)-1+1=4*(2*k) by omega,A3,
         Nat.zero_mul]) _ ?_;
        change(if hs:_+1=2*k then _ else _)=_;rw[Ec (by omega)];
         exact px (Yn _ _ _ _ _ _ _ _ _ _ (by omega) rfl) rfl)
     | (dsimp only[zK,zF,qe];rw[Ec (by omega),Eb rfl];first
        | (refine l _ 0 (2*k-1) (by omega) (by omega) (by omega) _ ?_;
           change(if hs:_+1=2*k then _ else _)=_;rw[Ed (by omega)])
        | (refine l _ 0 (2*k-v.1.1.1) (by omega) (by omega) (by omega) _ ?_;
           change(if hs:_+1=2*k then _ else _)=_;rw[Ec (by omega)];
            exact px (Yn _ _ _ _ _ _ _ _ _ _ (by omega) rfl) rfl))))
 · by_cases h2:v.1.2.1=2*k+1
   · have _:1≤v.1.1.1∧v.1.1.1≤2*k:=
      ⟨by by_contra h;exact VK ⟨El (by omega),Em h2⟩,by by_contra h;exact VK ⟨Em (by omega),Em h2⟩⟩
     rcases(by omega:v.1.1.1=1∨(v.1.1.1≠1∧v.1.1.1=2*k)∨(v.1.1.1≠1∧v.1.1.1≠2*k)) with ha|⟨ha,hb⟩|⟨ha,
      hb⟩<;>
       (first
        | refine q8 hk qfn qvn v _ ?_ (by conv_lhs=>dsimp only[zH];rw[Ec h1,Ed h2,Ed ha]) i hi
        | refine q8 hk qfn qvn v _ ?_ (by conv_lhs=>dsimp only[zH];rw[Ec h1,Ed h2,Ec ha,Ed hb]) i hi
        | refine q8 hk qfn qvn v _ ?_ (by conv_lhs=>dsimp only[zH];rw[Ec h1,Ed h2,Ec ha,
          Ec hb]) i hi)<;>
      (apply B<;>(repeat(first|rw[A8]|rw[A9]);first
       | (refine Xk hk _ _ _ _ _ (by omega) _ ?_;split_ifs<;>first|omega|rfl)
       | (refine Z3 hk _ _ _ _ _ (by omega) _ ?_;rw[Ec (by omega)];
          exact px (Yl _ _ _ _ _ _ _ _ _ _ rfl (by omega)) rfl)
       | (dsimp only[zK,zF];simp only[show(2:Fn 4).1=2 from rfl];dsimp only[zk];rw[Ec (by omega),
         Ec (by omega),Ed ⟨rfl,rfl⟩];rfl)
       | (dsimp only[zK,
         zF];simp only[show(3:Fn 4).1=3 from rfl];
          refine l _ 2 0 (by omega) (by omega) (by omega) _ ?_;
           change(if hs:_+1=2*k then _ else _)=_;rw[Ec (by omega)])
       | (dsimp only[zK,zF,qe];rw[Ec (by omega),Eb rfl];first
          | (refine l _ 2 (2*k-1) (by omega) (by omega) (by omega) _ ?_;
             change(if hs:_+1=2*k then _ else _)=_;rw[Ed (by omega)])
          | (refine l _ 2 (v.1.1.1-1) (by omega) (by omega) (by omega) _ ?_;
             change(if hs:_+1=2*k then _ else _)=_;rw[Ec (by omega)];
              exact px (Yn _ _ _ _ _ _ _ _ _ _ (by omega) rfl) rfl))))
   · by_cases h3:v.1.1.1=0
     · have _:1≤v.1.2.1∧v.1.2.1≤2*k:=
        ⟨by by_contra h;exact VK ⟨El h3,El (by omega)⟩,by by_contra h;exact VK ⟨El h3,
         Em (by omega)⟩⟩
       rcases(by omega:v.1.2.1=1∨(v.1.2.1≠1∧v.1.2.1=2*k)∨(v.1.2.1≠1∧v.1.2.1≠2*k)) with ha|⟨ha,
        hb⟩|⟨ha,hb⟩<;>
         (first
          | refine q8 hk qfn qvn v _ ?_ (by conv_lhs=>dsimp only[zH];rw[Ec h1,Ec h2,Ed h3,
            Ed ha]) i hi
          | refine q8 hk qfn qvn v _ ?_ (by conv_lhs=>dsimp only[zH];rw[Ec h1,Ec h2,Ed h3,Ec ha,
            Ed hb]) i hi
          | refine q8 hk qfn qvn v _ ?_ (by conv_lhs=>dsimp only[zH];rw[Ec h1,Ec h2,Ed h3,Ec ha,
            Ec hb]) i hi)<;>
        (apply B<;>(repeat(first|rw[A8]|rw[A9]);first
         | (refine ZT hk _ _ _ _ _ (by omega) _ ?_;rw[Ec (by omega)])
         | (refine Z3 hk _ _ _ _ _ (by omega) _ ?_;split_ifs<;>first|omega|rfl)
         | (dsimp only[zK,zF];simp only[show(3:Fn 4).1=3 from rfl];dsimp only[zk];rw[Ec (by omega),
           Ec (by omega),Ec (by omega),Ed ⟨rfl,rfl⟩];simp)
         | (dsimp only[zK,
           zF];simp only[show(0:Fn 4).1=0 from rfl];
            refine l _ 1 0 (by omega) (by omega) (by omega) _ ?_;
             change(if hs:_+1=2*k then _ else _)=_;rw[Ec (by omega)])
         | (dsimp only[zK,zF,qd];rw[Ec (by omega),Eb rfl];first
            | (refine l _ 1 (2*k-1) (by omega) (by omega) (by omega) _ ?_;
               change(if hs:_+1=2*k then _ else _)=_;rw[Ed (by omega)])
            | (refine l _ 1 (v.1.2.1-1) (by omega) (by omega) (by omega) _ ?_;
               change(if hs:_+1=2*k then _ else _)=_;rw[Ec (by omega)];
                exact px (Yl _ _ _ _ _ _ _ _ _ _ rfl (by omega)) rfl))))
     · by_cases h4:v.1.1.1=2*k+1
       · have _:1≤v.1.2.1∧v.1.2.1≤2*k:=
          ⟨by by_contra h;exact VK ⟨Em h4,El (by omega)⟩,by by_contra h;exact VK ⟨Em h4,
           Em (by omega)⟩⟩
         rcases(by omega:v.1.2.1=1∨(v.1.2.1≠1∧v.1.2.1=2*k)∨(v.1.2.1≠1∧v.1.2.1≠2*k)) with ha|⟨ha,
          hb⟩|⟨ha,hb⟩<;>
           (first
            | refine q8 hk qfn qvn v _ ?_ (by conv_lhs=>dsimp only[zH];rw[Ec h1,Ec h2,Ec h3,Ed h4,
              Ed ha]) i hi
            | refine q8 hk qfn qvn v _ ?_ (by conv_lhs=>dsimp only[zH];rw[Ec h1,Ec h2,Ec h3,Ed h4,
              Ec ha,Ed hb]) i hi
            | refine q8 hk qfn qvn v _ ?_ (by conv_lhs=>dsimp only[zH];rw[Ec h1,Ec h2,Ec h3,Ed h4,
              Ec ha,Ec hb]) i hi)<;>
          (apply B<;>(repeat(first|rw[A8]|rw[A9]);first
           | (refine Xd hk _ _ _ _ _ (by omega) _ ?_;split_ifs<;>first|omega|rfl)
           | (refine Xk hk _ _ _ _ _ (by omega) _ ?_;rw[Ec (by omega)];
              exact px (Yn _ _ _ _ _ _ _ _ _ _ (by omega) (by omega)) rfl)
           | (dsimp only[zK,
             zF];simp only[show(1:Fn 4).1=1 from rfl];dsimp only[zk];rw[Ec (by omega),Ed ⟨rfl,
              rfl⟩];rfl)
           | (dsimp only[zK,
             zF];simp only[show(2:Fn 4).1=2 from rfl];
              refine l _ 3 0 (by omega) (by omega) (by omega) _ ?_;
               change(if hs:_+1=2*k then _ else _)=_;rw[Ec (by omega)];
                exact px (Yl _ _ _ _ _ _ _ _ _ _ rfl (by omega)) rfl)
           | (dsimp only[zK,zF,qd];rw[Ec (by omega),Eb rfl];first
              | (refine l _ 3 (2*k-1) (by omega) (by omega) (by omega) _ ?_;
                 change(if hs:_+1=2*k then _ else _)=_;rw[Ed (by omega)])
              | (refine l _ 3 (2*k-v.1.2.1) (by omega) (by omega) (by omega) _ ?_;
                 change(if hs:_+1=2*k then _ else _)=_;rw[Ec (by omega)];
                  exact px (Yl _ _ _ _ _ _ _ _ _ _ rfl (by omega)) rfl))))
       · refine q8 hk qfn qvn v _ ?_
          (by conv_lhs=>dsimp only[zH];rw[Ec h1,Ec h2,Ec h3,Ec h4]) i hi
         apply C<;>(repeat(first|rw[A8]|rw[A9]);first
          | (refine ZT hk _ _ _ _ _ (by omega) _ ?_;rw[Ec (by omega)])
          | (refine Xd hk _ _ _ _ _ (by omega) _ ?_;rw[Ec (by omega)];
             exact px (Yl _ _ _ _ _ _ _ _ _ _ (by omega) rfl) rfl)
          | (refine Xk hk _ _ _ _ _ (by omega) _ ?_;rw[Ec (by omega)];
             exact px (Yn _ _ _ _ _ _ _ _ _ _ rfl (by omega)) rfl)
          | (refine Z3 hk _ _ _ _ _ (by omega) _ ?_;rw[Ec (by omega)]))
private abbrev zU (n x y : ℕ) :Prop:= (x=0∨x=n)∧ (y=0∨y=n)
private lemma Kz {k : ℕ} (hk : 1 ≤ k)
 (RB : ∀ (v : zD k) (d : zM k × Bool), d ∈ zH hk v ↔ zy hk d = v)
 (jM : ∀ v : zD k, 3 ≤ (zH hk v).length)
 (yD : ∀ v : zD k, ((zH hk v).map (fun d => zy hk (d.1, !d.2))).Nodup) :
 let yR:zD k->zD k->Prop:=fun u v=>∃ d:zM k×Bool,zy hk d=u∧zy hk (d.1,!d.2)=v
 ∀ a b u v:zD k,u≠a->u≠b->v≠a->v≠b->Am (fun p q=>p≠a∧p≠b∧q≠a∧q≠b∧yR p q) u v:=by
 have _:2≤2*k:=by omega
 let yR:zD k->zD k->Prop:=fun u v=>∃ d:zM k×Bool,zy hk d=u∧zy hk (d.1,!d.2)=v
 have XP:∀ u v,yR u v->yR v u:=fun _ _ ⟨d,a,b⟩=>⟨(d.1,!d.2),b,by simpa using a⟩
 have VQ:∀(x y:ℕ) (hx:x<2*k+1) (hy:y<2*k+2) (h:¬((y=0∨y=2*k+1)∧(x=0∨x=2*k)))
  (c1:¬zU (2*k+1) x y) (c2:¬zU (2*k+1) (x+1) y),
  yR (zq hk x y (by omega) hy c1) (zq hk (x+1) y (by omega) hy c2):=
  fun x y hx hy h _ _=>⟨(qe x y hx hy h,false),rfl,rfl⟩
 have UN:∀(x y:ℕ) (hx:x<2*k+2) (hy:y<2*k+1) (h:¬((x=0∨x=2*k+1)∧(y=0∨y=2*k)))
  (c1:¬zU (2*k+1) x y) (c2:¬zU (2*k+1) x (y+1)),
  yR (zq hk x y hx (by omega) c1) (zq hk x (y+1) hx (by omega) c2):=
  fun x y hx hy h _ _=>⟨(qd x y hx hy h,false),rfl,rfl⟩
 have y5:∀ a b u v:zD k,u≠a->u≠b->v≠a->v≠b->Am (fun p q=>p≠a∧p≠b∧q≠a∧q≠b∧yR p q) u v:=by
  intro a b;let sr:=Am (fun p q:zD k=>p≠a∧p≠b∧q≠a∧q≠b∧yR p q)
  have G:∀ p q,sr p q->sr q p:=fun _ _ h=>yr (fun _ _ ⟨h1,h2,h3,h4,ha⟩=>⟨h3,h4,h1,h2,XP _ _ ha⟩) h
  have Q:∀ p q:zD k,p≠a->p≠b->q≠a->q≠b->yR p q->sr p q:=fun _ _ h1 h2 h3 h4 ha=>D6 ⟨h1,h2,h3,h4,ha⟩
  let H:ℕ->Prop:=fun y=>y<2*k+2∧a.1.2.1≠y∧b.1.2.1≠y
  let I:ℕ->Prop:=fun x=>x<2*k+2∧a.1.1.1≠x∧b.1.1.1≠x
  have X:∀{p:zD k},H p.1.2.1->p≠a∧p≠b:=fun⟨_,ha,hb⟩=>⟨fun h=>ha (cA (fun z:zD k=>z.1.2.1) h).symm,
    fun h=>hb (cA (fun z:zD k=>z.1.2.1) h).symm⟩
  have S:∀{p:zD k},I p.1.1.1->p≠a∧p≠b:=fun⟨_,ha,hb⟩=>⟨fun h=>ha (cA (fun z:zD k=>z.1.1.1) h).symm,
    fun h=>hb (cA (fun z:zD k=>z.1.1.1) h).symm⟩
  have QY:∀ p q:zD k,p.1.2.1=q.1.2.1->H p.1.2.1->sr p q:=by
   intro p q hy l
   have Y:∀ z:zD k,z.1.2.1=p.1.2.1->sr (zq hk 1 p.1.2.1 (by omega) p.1.2.2 (by omega)) z:=by
    intro z hz
    have Zg:∀ d (hd:1+d<2*k+2) (hc:¬zU (2*k+1) (1+d) p.1.2.1),
     sr (zq hk 1 p.1.2.1 (by omega) p.1.2.2 (by omega))
       (zq hk (1+d) p.1.2.1 hd p.1.2.2 hc):=by
     intro d;induction d with
     | zero=>intro _ _;exact D5
     | succ d ih=>
      intro hd hc;have Yv:¬zU (2*k+1) (1+d) p.1.2.1:=by dsimp[zU] at hc ⊢;omega
      refine D7 (ih (by omega) Yv) ?_;have ZJ:=X (p:=zq hk (1+d) p.1.2.1 (by omega) p.1.2.2 Yv) l
      have X3:=X (p:=zq hk (1+(d+1)) p.1.2.1 hd p.1.2.2 hc) l
      exact Q _ _ ZJ.1 ZJ.2 X3.1 X3.2
        (VQ (1+d) p.1.2.1 (by omega) p.1.2.2 (by dsimp[zU] at hc;omega) Yv hc)
    by_cases K0:z.1.1.1=0
    · have o:¬zU (2*k+1) 0 p.1.2.1:=by
       have:=z.2;dsimp[zU] at this ⊢;omega
      have dN:z=zq hk 0 p.1.2.1 (by omega) p.1.2.2 o:=Subtype.ext (px (fx K0) (fx hz));rw[dN]
      have ZJ:=X (p:=zq hk 0 p.1.2.1 (by omega) p.1.2.2 o) l
      have X3:=X (p:=zq hk 1 p.1.2.1 (by omega) p.1.2.2 (by omega)) l
      exact G _ _ (Q _ _ ZJ.1 ZJ.2 X3.1 X3.2
        (VQ 0 p.1.2.1 (by omega) p.1.2.2 (by dsimp[zU] at o;omega) o _))
    · have o:¬zU (2*k+1) (1+(z.1.1.1-1)) p.1.2.1:=by
       have:=z.2;dsimp[zU] at this ⊢;omega
      convert Zg (z.1.1.1-1) (by have:=z.1.1.2;omega) o using 1
      exact Subtype.ext (px (fx (by dsimp[zq];omega)) (fx hz))
   exact D7 (G _ _ (Y p rfl)) (Y q hy.symm)
  have Q0:∀ p q:zD k,p.1.1.1=q.1.1.1->I p.1.1.1->sr p q:=by
   intro p q hx l
   have Y:∀ z:zD k,z.1.1.1=p.1.1.1->sr (zq hk p.1.1.1 1 p.1.1.2 (by omega) (by omega)) z:=by
    intro z hz
    have Zg:∀ d (hd:1+d<2*k+2) (hc:¬zU (2*k+1) p.1.1.1 (1+d)),
     sr (zq hk p.1.1.1 1 p.1.1.2 (by omega) (by omega))
       (zq hk p.1.1.1 (1+d) p.1.1.2 hd hc):=by
     intro d;induction d with
     | zero=>intro _ _;exact D5
     | succ d ih=>
      intro hd hc;have Yv:¬zU (2*k+1) p.1.1.1 (1+d):=by dsimp[zU] at hc ⊢;omega
      refine D7 (ih (by omega) Yv) ?_;have ZJ:=S (p:=zq hk p.1.1.1 (1+d) p.1.1.2 (by omega) Yv) l
      have X3:=S (p:=zq hk p.1.1.1 (1+(d+1)) p.1.1.2 hd hc) l
      exact Q _ _ ZJ.1 ZJ.2 X3.1 X3.2
        (UN p.1.1.1 (1+d) p.1.1.2 (by omega) (by dsimp[zU] at hc;omega) Yv hc)
    by_cases Z:z.1.2.1=0
    · have o:¬zU (2*k+1) p.1.1.1 0:=by
       have:=z.2;dsimp[zU] at this ⊢;omega
      have dN:z=zq hk p.1.1.1 0 p.1.1.2 (by omega) o:=Subtype.ext (px (fx hz) (fx Z));rw[dN]
      have ZJ:=S (p:=zq hk p.1.1.1 0 p.1.1.2 (by omega) o) l
      have X3:=S (p:=zq hk p.1.1.1 1 p.1.1.2 (by omega) (by omega)) l
      exact G _ _ (Q _ _ ZJ.1 ZJ.2 X3.1 X3.2
        (UN p.1.1.1 0 p.1.1.2 (by omega) (by dsimp[zU] at o;omega) o _))
    · have o:¬zU (2*k+1) p.1.1.1 (1+(z.1.2.1-1)):=by
       have:=z.2;dsimp[zU] at this ⊢;omega
      convert Zg (z.1.2.1-1) (by have:=z.1.2.2;omega) o using 1
      exact Subtype.ext (px (fx hz) (fx (by dsimp[zq];omega)))
   exact D7 (G _ _ (Y p rfl)) (Y q hx.symm)
  have T:∀ p q:zD k,H p.1.2.1->I q.1.1.1->sr p q:=by
   intro p q J O;set y:=p.1.2.1;set x:=q.1.1.1
   by_cases r:zU (2*k+1) x y
   · have Sk:∃(pr pc:zD k),pr.1.2.1=y∧pc.1.1.1=x∧yR pr pc:=by
      rcases r with⟨K0|hx1,Z|hy1⟩
      · exact⟨zq hk 1 0 (by omega) (by omega) (by omega),zq hk 0 1 (by omega) (by omega) (by omega),
         Z.symm,K0.symm,⟨(Sum.inr 0,true),rfl,rfl⟩⟩
      · exact⟨zq hk 1 (2*k+1) (by omega) (by omega) (by omega),
         zq hk 0 (2*k) (by omega) (by omega) (by omega),
         hy1.symm,K0.symm,⟨(Sum.inr 3,false),rfl,rfl⟩⟩
      · exact⟨zq hk (2*k) 0 (by omega) (by omega) (by omega),
         zq hk (2*k+1) 1 (by omega) (by omega) (by omega),
         Z.symm,hx1.symm,⟨(Sum.inr 1,false),rfl,rfl⟩⟩
      · exact⟨zq hk (2*k) (2*k+1) (by omega) (by omega) (by omega),
         zq hk (2*k+1) (2*k) (by omega) (by omega) (by omega),
         hy1.symm,hx1.symm,⟨(Sum.inr 2,true),rfl,rfl⟩⟩
     obtain⟨pr,pc,bY,P,Jh⟩:=Sk;have gb:=X (p:=pr) (bY.symm▸J);have VK:=S (p:=pc) (P.symm▸O)
     exact D7 (QY p pr bY.symm J) (D7 (Q pr pc gb.1 gb.2 VK.1 VK.2 Jh) (Q0 pc q P (P.symm▸O)))
   · let gZ:=zq hk x y q.1.1.2 p.1.2.2 r;exact D7 (QY p gZ rfl J) (Q0 gZ q rfl O)
  obtain⟨Jk,WY⟩:∃ Jk,I Jk:=by
   obtain h0|h1|h2:=zz a.1.1.1 b.1.1.1 [0] [1] [2] (by simp) (by simp) (by simp)
   · exact⟨0,by omega,(h0 0 (by simp)).1.symm,(h0 0 (by simp)).2.symm⟩
   · exact⟨1,by omega,(h1 1 (by simp)).1.symm,(h1 1 (by simp)).2.symm⟩
   · exact⟨2,by omega,(h2 2 (by simp)).1.symm,(h2 2 (by simp)).2.symm⟩
  obtain⟨XL,WU⟩:∃ XL,H XL:=by
   obtain h0|h1|h2:=zz a.1.2.1 b.1.2.1 [0] [1] [2] (by simp) (by simp) (by simp)
   · exact⟨0,by omega,(h0 0 (by simp)).1.symm,(h0 0 (by simp)).2.symm⟩
   · exact⟨1,by omega,(h1 1 (by simp)).1.symm,(h1 1 (by simp)).2.symm⟩
   · exact⟨2,by omega,(h2 2 (by simp)).1.symm,(h2 2 (by simp)).2.symm⟩
  let U:zD k:=zq hk Jk 1 WY.1 (by omega) (by omega)
  let YA:zD k:=zq hk 1 XL (by omega) WU.1 (by omega);have bp:sr YA U:=T YA U WU WY
  have WQ:∀ z:zD k,z≠a->z≠b->sr z U:=by
    intro z za zb
    by_cases hr:H z.1.2.1
    · exact T z U hr WY
    · by_cases hc:I z.1.1.1
      · exact D7 (G _ _ (T YA z WU hc)) bp
      · set Nz:=(zH hk z).map (fun d=>zy hk (d.1,!d.2));have U8:3≤Nz.length:=by simpa[Nz] using jM z
        have YC:Nz.Nodup:=yD z
        let w0:=Nz[0]'(by omega);let w1:=Nz[1]'(by omega);let w2:=Nz[2]'(by omega)
        have Xb:w0≠w1:=fun h=>by have:=(List.Nodup.getElem_inj_iff YC).mp h;omega
        have Xt:w1≠w2:=fun h=>by have:=(List.Nodup.getElem_inj_iff YC).mp h;omega
        have g0:w0≠w2:=fun h=>by have:=(List.Nodup.getElem_inj_iff YC).mp h;omega
        obtain⟨w,b0,wa,wb⟩:∃ w∈Nz,w≠a∧w≠b:=by
          obtain h0|h1|h2:=zz a b [w0] [w1] [w2] (by simp[Xb]) (by simp[Xt]) (by simp[g0])
          · exact⟨w0,List.getElem_mem _,h0 w0 (by simp)⟩
          · exact⟨w1,List.getElem_mem _,h1 w1 (by simp)⟩
          · exact⟨w2,List.getElem_mem _,h2 w2 (by simp)⟩
        obtain⟨d,RO,rfl⟩:=List.mem_map.mp b0;have gV:zy hk d=z:=(RB z d).mp RO
        let w:=zy hk (d.1,!d.2);have gw:sr z w:=Q z w za zb wa wb ⟨d,gV,rfl⟩
        have Vn:∀ q:zM k×Bool,let a':=zy hk q;let b':=zy hk (q.1,!q.2)
           (b'.1.1.1=a'.1.1.1∧b'.1.2.1≠a'.1.2.1)∨
           (b'.1.2.1=a'.1.2.1∧b'.1.1.1≠a'.1.1.1)∨
           (b'.1.2.1≠a'.1.2.1∧zU (2*k+1) a'.1.1.1 b'.1.2.1)∨
           (b'.1.1.1≠a'.1.1.1∧zU (2*k+1) b'.1.1.1 a'.1.2.1):=by
          rintro⟨((⟨⟨i,j⟩,_⟩|⟨⟨i,j⟩,_⟩)|⟨c,hc_⟩),_|_⟩
          · exact Em (El ⟨rfl,by simp[zy,qi,zq]⟩)
          · exact Em (El ⟨rfl,by simp[zy,qi,zq]⟩)
          · exact El ⟨rfl,by simp[zy,qi,zq]⟩
          · exact El ⟨rfl,by simp[zy,qi,zq]⟩
          · have Yv:∀(q:ℕ) (hq:q<4),let a':=zy hk (Sum.inr ⟨q,hq⟩,false)
             let b':=zy hk (Sum.inr ⟨q,hq⟩,true)
             (b'.1.2.1≠a'.1.2.1∧zU (2*k+1) a'.1.1.1 b'.1.2.1)∨
             (b'.1.1.1≠a'.1.1.1∧zU (2*k+1) b'.1.1.1 a'.1.2.1):=by
             rintro(_|_|_|_|q) hq
             · exact El ⟨by change 0≠1;omega,El rfl,El rfl⟩
             · exact Em ⟨(Ch (Cf (Bw (2*k)) Er)).symm,Em rfl,El rfl⟩
             · exact El ⟨(Ch (Cf (Bw (2*k)) Er)).symm,Em rfl,Em rfl⟩
             · exact Em ⟨by change 0≠1;omega,El rfl,Em rfl⟩
             · change q+4<4 at hq;omega
            exact Em (Em (Yv c hc_))
          · have Rx:∀(q:ℕ) (hq:q<4),let a':=zy hk (Sum.inr ⟨q,hq⟩,true)
             let b':=zy hk (Sum.inr ⟨q,hq⟩,false)
             (b'.1.2.1≠a'.1.2.1∧zU (2*k+1) a'.1.1.1 b'.1.2.1)∨
             (b'.1.1.1≠a'.1.1.1∧zU (2*k+1) b'.1.1.1 a'.1.2.1):=by
             rintro(_|_|_|_|q) hq
             · exact Em ⟨by change 0≠1;omega,El rfl,El rfl⟩
             · exact El ⟨by change 0≠1;omega,Em rfl,El rfl⟩
             · exact Em ⟨(Ch (Cf (Bw (2*k)) Er)).symm,Em rfl,Em rfl⟩
             · exact El ⟨(Ch (Cf (Bw (2*k)) Er)).symm,El rfl,Em rfl⟩
             · change q+4<4 at hq;omega
            exact Em (Em (Rx c hc_))
        have Wl:(w.1.1.1=z.1.1.1∧w.1.2.1≠z.1.2.1)∨(w.1.2.1=z.1.2.1∧w.1.1.1≠z.1.1.1)∨
           (w.1.2.1≠z.1.2.1∧zU (2*k+1) z.1.1.1 w.1.2.1)∨
           (w.1.1.1≠z.1.1.1∧zU (2*k+1) w.1.1.1 z.1.2.1):=by
          rw[←gV];exact Vn d
        clear QY Q0 w0 w1 w2 Xb Xt g0 U8 YC RB jM yD
        have Qv:(a.1.2.1=z.1.2.1∧b.1.1.1=z.1.1.1)∨(b.1.2.1=z.1.2.1∧a.1.1.1=z.1.1.1):=by
          have h1:a.1.2.1=z.1.2.1∨b.1.2.1=z.1.2.1:=by have:=z.1.2.2;dsimp only[H] at hr;omega
          have h2:a.1.1.1=z.1.1.1∨b.1.1.1=z.1.1.1:=by have:=z.1.1.2;dsimp only[I] at hc;omega
          rcases h1 with WX|RA<;>rcases h2 with ha2|RK
          · exact Ez (Subtype.ext (px (fx ha2.symm) (fx WX.symm))) za
          · exact El ⟨WX,RK⟩
          · exact Em ⟨RA,ha2⟩
          · exact Ez (Subtype.ext (px (fx RK.symm) (fx RA.symm))) zb
        have Sa:H w.1.2.1∨I w.1.1.1:=by
          rcases Wl with⟨C,B⟩|⟨B,C⟩|⟨B,r⟩|⟨C,r⟩
          · left;rcases Qv with⟨h1,h2⟩|⟨h1,h2⟩
            · exact⟨w.1.2.2,by omega,fun he=>
               wb (Subtype.ext (px (fx (C.trans h2.symm)) (fx he.symm)))⟩
            · exact⟨w.1.2.2,fun he=>
               wa (Subtype.ext (px (fx (C.trans h2.symm)) (fx he.symm))),by omega⟩
          · right;rcases Qv with⟨h1,h2⟩|⟨h1,h2⟩
            · exact⟨w.1.1.2,fun he=>
               wa (Subtype.ext (px (fx he.symm) (fx (B.trans h1.symm)))),by omega⟩
            · exact⟨w.1.1.2,by omega,fun he=>
               wb (Subtype.ext (px (fx he.symm) (fx (B.trans h1.symm))))⟩
          · left;rcases Qv with⟨h1,h2⟩|⟨h1,h2⟩
            · exact⟨w.1.2.2,by omega,fun he=>b.2 ⟨h2.symm▸r.1,he.symm▸r.2⟩⟩
            · exact⟨w.1.2.2,fun he=>a.2 ⟨h2.symm▸r.1,he.symm▸r.2⟩,by omega⟩
          · right;rcases Qv with⟨h1,h2⟩|⟨h1,h2⟩
            · exact⟨w.1.1.2,fun he=>a.2 ⟨he.symm▸r.1,h1.symm▸r.2⟩,by omega⟩
            · exact⟨w.1.1.2,by omega,fun he=>b.2 ⟨he.symm▸r.1,h1.symm▸r.2⟩⟩
        rcases Sa with b1|a9
        · exact D7 gw (T w U b1 WY)
        · exact D7 gw (D7 (G _ _ (T YA w WU a9)) bp)
  intro u v ua ub va vb;exact D7 (WQ u ua ub) (G _ _ (WQ v va vb))
 exact y5
private lemma Vh {k : ℕ} (hk : 1 ≤ k) (S : zc) (eE : zM k ≃ Fn S.E) (eF : qP k ≃ Fn S.F)
 (q : ∀ d, S.lf d = (zK hk (eE.symm d.1, d.2)).map eF)
 (B : ∀ o, S.qF0 o = (zk hk (o.map eF.symm)).map (fun d => (eE d.1, d.2)))
 (C : ∀ d, S.qP0 d = zF (eE.symm d.1, d.2)) :
 ∃ R:Ai S.qtd,R.numGens=2∧R.relLen=4∧IsPrimitiveWord R.relator∧(∀ f,R.faceOrient f=true):=by
 let K:=S.qtd;let Z1:zM k×Bool->Fn S.E×Bool:=fun d=>(eE d.1,d.2)
 let yN:Fn S.E×Bool->zM k×Bool:=fun d=>(eE.symm d.1,d.2)
 let XM:Op (qP k)->Op (Fn S.F):=Option.map eF;let Zi:Op (Fn S.F)->Op (qP k):=Option.map eF.symm
 have yz:=Zf hk
 have qfn:∀ o:Op (qP k),0<(zk hk o).length:=by
  rintro(_|⟨i,j⟩)
  · simp only[zk,B4];omega
  · dsimp only[zk];split_ifs<;>simp
 let w4:ZM 4->FL 2:=fun z=>match z.val with|0=>qp|1=>qf|2=>qZ|_=>yL
 have G:IsPrimitiveWord w4:=by
  refine⟨by omega,fun⟨p,hp⟩ Je=> ?_⟩;rcases p with _|_|_|_|p
  · rfl
  · exact Ez (cA (fun x=>x.1.1) (Je 0)) (by intro hx;cases hx)
  · cases cA Prod.snd (Je 0)
  · exact Ez (cA (fun x=>x.1.1) (Je 0)) (by intro hx;cases hx)
  · change p+4<4 at hp;omega
 let r:zM k->ℕ:=fun e=>match e with|Sum.inl _=>1|Sum.inr _=>2
 let l:zM k×Bool->ZM 4:=fun d=>match d.1,d.2 with
  | Sum.inl (Sum.inl _),false=>0|Sum.inl (Sum.inl _),true=>2
  | Sum.inl (Sum.inr _),false=>1|Sum.inl (Sum.inr _),true=>3
  | Sum.inr c,_=>match c.1 with|0=>3|1=>0|2=>1|_=>2
 let R:Ai K:={
   numGens:=2
   relLen:=4,relator:=w4
   cycReduced:=⟨by omega,by
    rintro⟨z,hz⟩
    rcases z with _|_|_|_|z<;>first|(change z+4<4 at hz;omega) |
     (intro h;exact Ez (cA (fun x=>x.1.1) h) (by intro hx;cases hx))⟩
   edgeLen:=fun e=>r (eE.symm e)
   edgeLen_pos:=fun e=>by cases eE.symm e<;>simp[r]
   faceOrient:=fun _=>true,dartStart:=fun d=>l (yN d)
   face_perimeter:=fun f=>by
    refine(zc.qfs1 S f (fun e=>r (eE.symm e))).trans ?_
    simp only[B,C4,Function.comp_def,Equiv.symm_apply_apply,Option.map_some]
    rcases eF.symm f with⟨i,j⟩
    dsimp only[zk];split_ifs<;>rfl
   dartStart_faceNext:=fun d f ji=>by
    rw[zc.qfn1 S d,Eb rfl]
    have J:∃ p:qP k,zK hk (yN d)=some p:=by
     cases h:zK hk (yN d) with
     | none=>change S.lf d=some f at ji;rw[q,h] at ji;cases ji
     | some p=>exact⟨p,rfl⟩
    obtain⟨⟨fi,fj⟩,Qj⟩:=J
    have H:Zi (S.lf d)=some (fi,fj):=by rw[q,Qj];exact cA some (eF.symm_apply_apply _)
    have Q:zF (yN d)<(zk hk (some (fi,fj))).length:=Qj▸(yz _).1
    have T:(zk hk (some (fi,fj)))[zF (yN d)]'Q=yN d:=(zS (zk hk) Qj.symm _ _ rfl).trans (yz _).2
    simp only[B,C,q,B5,E3,yN,Equiv.symm_apply_apply]
    have he:Zi (XM (zK hk (yN d)))=some (fi,fj):=by rw[Qj];exact cA some (eF.symm_apply_apply _)
    have I:(zF (yN d)+1)%(zk hk (Zi (XM (zK hk (yN d))))).length<
     (zk hk (Zi (XM (zK hk (yN d))))).length:=
     An _ (by rw[he];exact qfn _)
    have O:l ((zk hk (Zi (XM (zK hk (yN d)))))[
     (zF (yN d)+1)%(zk hk (Zi (XM (zK hk (yN d))))).length]'I)=
     l ((zk hk (some (fi,fj)))[(zF (yN d)+1)%(zk hk (some (fi,fj))).length]'(An _ (qfn _))):=
     cA l (zS (zk hk) he I (An _ (qfn _)) (by rw[he]))
    have P:∀ t (ht:t<(zk hk (some (fi,fj))).length),
     l ((zk hk (some (fi,fj)))[(t+1)%(zk hk (some (fi,fj))).length]'(An _ (qfn _)))=
     l ((zk hk (some (fi,fj)))[t]'ht)+↑(r ((zk hk (some (fi,fj)))[t]'ht).1):=by
     intro t ht;dsimp only[zk] at ht ⊢
     split_ifs at ht ⊢ <;>
      (rcases t with _|_|_|_|t<;>first|(change _<3 at ht;omega)|(change _<4 at ht;
                                                                 omega)|(apply ZMod.val_injective 4;
                                                                         simp only[B2,B3,A3,Az,B0,l,
                                                                          r,qe,qd];rfl))
    rw[O];simpa only[T,yN] using P (zF (yN d)) Q
   shared_edge_label:=fun e f₀ f₁ t ht z2 zQ=>by
    rcases hd:eE.symm e with((_|_)|_)
    · simp only[r,hd] at ht ⊢;obtain rfl:t=0:=by omega
      simp only[dartRelatorLabel,dartRelatorSlot,↓reduceIte,yN,hd,l,Nat.cast_zero,add_zero];rfl
    · simp only[r,hd] at ht ⊢;obtain rfl:t=0:=by omega
      simp only[dartRelatorLabel,dartRelatorSlot,↓reduceIte,yN,hd,l,Nat.cast_zero,add_zero];rfl
    · change S.lf (e,true)=some f₁ at zQ;rw[q] at zQ;simp only[hd,zK,Option.map_none] at zQ;cases zQ
   shared_edge_reduced:=fun e f₀ f₁ t ht z2 zQ=>by
    apply zY G
    rcases hd:eE.symm e with((_|_)|_)
    · simp only[r,hd] at ht;obtain rfl:t=0:=by omega
      simp only[dartRelatorSlot,↓reduceIte,yN,hd,l,Nat.cast_zero,add_zero]
      intro h;exact Ez (cA ZMod.val h) (by change 0≠2;omega)
    · simp only[r,hd] at ht;obtain rfl:t=0:=by omega
      simp only[dartRelatorSlot,↓reduceIte,yN,hd,l,Nat.cast_zero,add_zero]
      intro h;exact Ez (cA ZMod.val h) (by change 1≠3;omega)
    · change S.lf (e,true)=some f₁ at zQ;rw[q] at zQ;simp only[hd,zK,
       Option.map_none] at zQ;cases zQ}
 exact⟨R,rfl,rfl,G,fun _=>rfl⟩
private lemma rDs {k s : ℕ} (hk : 1 ≤ k) (hs : s + 1 ≤ k) (d : zM k × Bool) (p : qP k)
    (hp : zK hk d = some p) (a1 : k ≤ p.1.1 + s) (a2 : p.1.1 ≤ k + s)
    (a3 : k ≤ p.2.1 + s) (a4 : p.2.1 ≤ k + s) :
    ∃ q : qP k, zK hk (d.1, !d.2) = some q ∧
      k ≤ q.1.1 + (s + 1) ∧ q.1.1 ≤ k + (s + 1) ∧ k ≤ q.2.1 + (s + 1) ∧ q.2.1 ≤ k + (s + 1) := by
 rcases d with⟨((⟨⟨i,j⟩,_⟩|⟨⟨i,j⟩,_⟩)|⟨c,hc⟩),_|_⟩
 · simp only[zK,Bool.not_false] at hp⊢;split_ifs at hp;obtain rfl:=Au hp
   dsimp at a1 a2 a3 a4;rw[Ed (show 0 < j.1 by omega)]
   exact⟨_,rfl,by dsimp;omega,by dsimp;omega,by dsimp;omega,by dsimp;omega⟩
 · simp only[zK,Bool.not_true] at hp⊢;split_ifs at hp;obtain rfl:=Au hp
   dsimp at a1 a2 a3 a4;rw[Ed (show j.1 < 2*k+1 by omega)]
   exact⟨_,rfl,by dsimp;omega,by dsimp;omega,by dsimp;omega,by dsimp;omega⟩
 · simp only[zK,Bool.not_false] at hp⊢;split_ifs at hp;obtain rfl:=Au hp
   dsimp at a1 a2 a3 a4;rw[Ed (show i.1 < 2*k+1 by omega)]
   exact⟨_,rfl,by dsimp;omega,by dsimp;omega,by dsimp;omega,by dsimp;omega⟩
 · simp only[zK,Bool.not_true] at hp⊢;split_ifs at hp;obtain rfl:=Au hp
   dsimp at a1 a2 a3 a4;rw[Ed (show 0 < i.1 by omega)]
   exact⟨_,rfl,by dsimp;omega,by dsimp;omega,by dsimp;omega,by dsimp;omega⟩
 · exfalso;rcases c with _|_|_|_|c<;>first|omega|(cases Au hp;dsimp at a1 a2 a3 a4;omega)
 · cases hp
private lemma pAdP (k : ℕ) (hk : 1 ≤ k) : ∃(K:Ah) (f:Fn K.numFaces) (R:Ai K),
  K.IsWeinbaumDiskShape∧K.IsSimple3ConnectedPolyhedral∧K.HasInteriorDualDepth f k∧
   R.numGens=2∧R.relLen=4∧IsPrimitiveWord R.relator∧
   (∀ g:Fn K.numFaces,R.faceOrient g=true):=by
 obtain⟨H,a7,C,l⟩:=Xu k hk;let eV:zD k≃Fn (Fintype.card (zD k)):=Bh (zD k)
 let eE:zM k≃Fn (Fintype.card (zM k)):=Bh (zM k);let eF:qP k≃Fn (Fintype.card (qP k)):=Bh (qP k)
 let m:=2*k;have yz:=fun d=>Zf hk d;have gk:2≤m:=by omega
 have hftag:=fun o t ht=>G9 hk o t ht
 have XD:∀ x:ℕ,x<4*m->x/m=0∨x/m=1∨x/m=2∨x/m=3:=fun x hx=>by
  have:x/m<4:=Nat.div_lt_of_lt_mul (by rw[By];exact hx);generalize x/m=q at this;omega
 have yf:∀ o:Op (qP k),((zk hk o).map (zy hk)).Nodup:=by
  have Y7:∀ v:zD k,(v.1.1.1,v.1.2.1)=(v.1.1.1,v.1.2.1):=fun _=>rfl;clear Y7;rintro(_|⟨i,j⟩)
  · apply List.Nodup.of_map (fun v:zD k=>(v.1.1.1,v.1.2.1));rw[C4,E6]
    intro⟨a,ha⟩ ⟨b,hb⟩ qr
    simp only[zk,B5,B4] at ha hb
    have Zm:∀ t (ht:t<4*m),let v:=zy hk ((zk hk none)[t]'(by simp only[zk,B4];exact ht))
     (v.1.1.1,v.1.2.1)=match t/m with
       | 0=>(m-t%m,0)|1=>(0,1+t%m)
       | 2=>(1+t%m,m+1)|_=>(m+1,m-t%m):=by
     intro t ht;have hs:t%m<m:=An _ (show 0<2*k by omega);have hq:=XD t ht
     rcases hq with hq'|hq'|hq'|hq'<;>
      (simp only[zk,B1,show t/(2*k)=t/m from rfl,show t%(2*k)=t%m from rfl,hq'];
       split_ifs<;>first|(simp[zy,qi,qe,qd,zq];dsimp only[m] at*;omega)|simp[zy,qi,qe,qd,zq,m])
    have ha':=Zm a ha;have Wx:=Zm b hb
    have Kr:(let v:=zy hk ((zk hk none)[a]'(by simp[zk,ha]));(v.1.1.1,v.1.2.1))=
       (let v:=zy hk ((zk hk none)[b]'(by simp[zk,hb]));(v.1.1.1,v.1.2.1)):=by
      simpa using qr
    rw[ha',Wx] at Kr;have gt:=XD a ha;have B:=XD b hb;have RG:a%m<m:=An _ (show 0<2*k by omega)
    have U4:b%m<m:=An _ (show 0<2*k by omega);apply fx
    rcases gt with r1|r1|r1|r1<;>rcases B with r2|r2|r2|r2<;>
      (simp only[r1,r2,
       Prod.mk.injEq] at Kr;have G:=(Bz a m).symm;have Ql:=(Bz b m).symm;rw[r1] at G;rw[r2] at Ql;
        dsimp only[m] at*;omega)
  · apply List.Nodup.of_map (fun v:zD k=>(v.1.1.1,v.1.2.1));rw[C4];dsimp only[zk]
    split_ifs<;>simp[zy,qi,qe,qd,zq]
 have qfn:∀ o:Op (qP k),0<(zk hk o).length:=by
  rintro(_|⟨i,j⟩)
  · simp[zk];omega
  · dsimp only[zk];split_ifs<;>simp
 have qfc:∀(o:Op (qP k)) (t:ℕ) (ht:t<(zk hk o).length),
  zy hk (((zk hk o)[t]'ht).1,!((zk hk o)[t]'ht).2)=zy hk ((zk hk o)[(t+1)%(zk hk o).length]'(
    An _ (qfn o))):=by
  rintro(_|f) t ht
  · have z9:(zk hk none).length=4*(2*k):=by simp[zk]
    have h0:=ZS hk t (z9▸ht);simpa only[z9] using h0
  · exact Xg hk f t ht
 have RB:=fun v d=>Rs hk v d;have yD:=fun v=>Wa hk v
 have X:∀ v:zD k,(zH hk v).Nodup:=fun v=>List.Nodup.of_map _ (yD v)
 have jM:∀ v:zD k,3≤(zH hk v).length:=by intro v;dsimp only[zH];split_ifs<;>simp
 have qvn:∀ v:zD k,0<(zH hk v).length:=fun v=>by have:=jM v;omega
 have qvr:=fun v i hi=>Gj hk qfn qvn v i hi
 let Z1:zM k×Bool->Fn (Fintype.card (zM k))×Bool:=fun d=>(eE d.1,d.2)
 let yN:Fn (Fintype.card (zM k))×Bool->zM k×Bool:=fun d=>(eE.symm d.1,d.2)
 let Zi:Op (Fn (Fintype.card (qP k)))->Op (qP k):=Option.map eF.symm
 let XM:Op (qP k)->Op (Fn (Fintype.card (qP k))):=Option.map eF
 let yR:zD k->zD k->Prop:=fun u v=>∃ d:zM k×Bool,zy hk d=u∧zy hk (d.1,!d.2)=v
 have y5:∀ a b u v:zD k,u≠a->u≠b->v≠a->v≠b->Am (fun p q=>p≠a∧p≠b∧q≠a∧q≠b∧yR p q) u v:=Kz hk RB jM yD
 have r:∀ d,∃ i:ℕ,∃ h:i<(zH hk (zy hk d)).length,(zH hk (zy hk d))[i]'h=d:=
  fun d=>List.mem_iff_getElem.mp ((RB _ d).mpr rfl)
 let qQ0:zM k×Bool->ℕ:=fun d=>D9 (r d)
 have hvpos:∀ d,qQ0 d<(zH hk (zy hk d)).length:=fun d=>D9 (Ep (r d))
 have Ua:∀ d,(zH hk (zy hk d))[qQ0 d]'(hvpos d)=d:=fun d=>Ep (Ep (r d))
 let S:zc:={
   V:=Fintype.card (zD k)
   E:=Fintype.card (zM k),F:=Fintype.card (qP k)
   faces_pos:=by rw[C];exact Nat.mul_pos (by omega) (by omega)
   euler:=l,src:=fun d=>eV (zy hk (yN d)),lf:=fun d=>XM (zK hk (yN d))
   qF0:=fun o=>(zk hk (Zi o)).map Z1,qP0:=fun d=>zF (yN d)
   hfpos:=fun d=>by
     have h:Zi (XM (zK hk (yN d)))=zK hk (yN d):=by cases zK hk (yN d)<;>simp[Zi,XM]
     simp only[B5,h];exact(yz (yN d)).1
   hfget:=fun⟨e,b⟩=>by
     have h:Zi (XM (zK hk (eE.symm e,b)))=zK hk (eE.symm e,b):=by
      cases zK hk (eE.symm e,b)<;>simp[Zi,XM]
     have hg:=(yz (eE.symm e,b)).2;simp only[E3]
     have Jz:(zk hk (Zi (XM (zK hk (eE.symm e,b)))))[zF (eE.symm e,b)]'
      (by rw[h];exact(yz _).1)=(eE.symm e,b):=
      (zS (zk hk) h _ _ rfl).trans hg
     rw[Jz];simp[Z1]
   hftag:=fun o i hi=>by
     simp only[B5] at hi;simp only[E3,yN,Z1,Equiv.symm_apply_apply,hftag (Zi o) i hi]
     cases o<;>simp[Zi,XM]
   qfd:=fun o=>List.Nodup.map
     (fun a b h=>px (eE.injective (Prod.mk.inj h).1) (Prod.mk.inj h).2)
     (List.Nodup.of_map _ (yf (Zi o)))
   qfn:=fun o=>by simp[qfn (Zi o)]
   qfc:=fun o i hi=>by
     simp only[B5] at hi;simpa[yN,Z1,dartRev] using cA eV (qfc (Zi o) i hi)
   qV0:=fun v=>(zH hk (eV.symm v)).map Z1,qQ0:=fun d=>qQ0 (yN d)
   hvpos:=fun d=>by simp[hvpos (yN d)]
   hvget:=fun⟨e,b⟩=>by
     simp only[E3,Equiv.symm_apply_apply,Ua];simp[Z1,yN]
   hvtag:=fun v i hi=>by
     simp only[B5] at hi
     simp only[E3,yN,Z1,Equiv.symm_apply_apply,
      (RB (eV.symm v) _).mp (List.getElem_mem hi),Equiv.apply_symm_apply]
   qvd:=fun v=>List.Nodup.map
     (fun a b h=>px (eE.injective (Prod.mk.inj h).1) (Prod.mk.inj h).2)
     (X (eV.symm v))
   qvn:=fun v=>by simp;have:=jM (eV.symm v);omega
   qvr:=fun v i hi=>by
     simp only[B5] at hi;have hr:=qvr (eV.symm v) i hi
     set dn:=(zH hk (eV.symm v))[(i+1)%(zH hk (eV.symm v)).length]'(
      An _ (by have:=jM (eV.symm v);omega))
     set dp:zM k×Bool:=(dn.1,!dn.2)
     have h:Zi (XM (zK hk dp))=zK hk dp:=by cases zK hk dp<;>simp[Zi,XM]
     simp only[B5,E3,dartRev,Equiv.coe_fn_mk,Z1,yN,Equiv.symm_apply_apply]
     exact cA Z1 ((zS (zk hk) h (An _ (qfn _)) (An _ (qfn _)) (by rw[h])).trans hr)
   conn:=fun u v=>by
     let a0:=eV.symm u;have J:=y5 a0 a0 (eV.symm u) (eV.symm v);clear J a0
     obtain⟨a,WX,ha2⟩:∃ a:zD k,eV.symm u≠a∧eV.symm v≠a:=by
      let v0:=zq hk 1 0 (by omega) (by omega) (by omega)
      let v1:=zq hk 1 1 (by omega) (by omega) (by omega)
      let v2:=zq hk 1 2 (by omega) (by omega) (by omega)
      obtain h0|h1|h2:=zz (eV.symm u) (eV.symm v)
        [v0] [v1] [v2] (by simp[v0,v1,zq]) (by simp[v1,v2,zq])
        (by simp[v0,v2,zq])
      · exact⟨v0,(h0 v0 (by simp)).1.symm,(h0 v0 (by simp)).2.symm⟩
      · exact⟨v1,(h1 v1 (by simp)).1.symm,(h1 v1 (by simp)).2.symm⟩
      · exact⟨v2,(h2 v2 (by simp)).1.symm,(h2 v2 (by simp)).2.symm⟩
     have Y:=y5 a a (eV.symm u) (eV.symm v) WX WX ha2 ha2
     have P:∀ x y,Am
      (fun p q:zD k=>p≠a∧p≠a∧q≠a∧q≠a∧yR p q) x y->
      Am (fun p q=>∃ d,eV (zy hk (yN d))=p∧eV (zy hk (yN (dartRev _ d)))=q) (eV x) (eV y):=by
      intro x y h;induction h with
      | refl=>exact D5
      | tail _ Qe ih=>
       rcases Qe.2.2.2.2 with⟨d,rfl,rfl⟩
       exact D4 ih ⟨Z1 d,by simp[yN,Z1],by simp[yN,Z1,dartRev]⟩
     simpa using P _ _ Y}
 let K:=zc.qtd S
 have Zb:∀ v:Fn K.numVertices,3≤K.vertexDegree v:=fun v=>by
  rw[show K.vertexDegree v=(S.qV0 v).length from zc.qvd1 S v];simpa[S] using jM (eV.symm v)
 have Yg:K.IsWeinbaumDiskShape:=⟨fun v hv=>by have:=Zb v;omega,fun v hv=>by have:=Zb v;omega,
   fun f d₁ d₂ h₁ h₂ hs=>zc.qfi1 S (some f)
    (by
       have Km:(((zk hk (Zi (some f))).map (zy hk)).map eV).Nodup:=
       List.Nodup.map eV.injective (yf (Zi (some f)))
       simpa only[S,C4,Function.comp_def,yN,Z1,Equiv.symm_apply_apply] using Km) h₁ h₂ hs⟩
 have ji:∀ d,K.src d≠K.dst d:=fun d h=>by
  rcases d with⟨e,b⟩
  have qr:zy hk (eE.symm e,b)=zy hk (eE.symm e,!b):=by
   simpa only[S,zc.qtd,yN,dartRev,Equiv.coe_fn_mk] using eV.injective h
  revert qr;rcases eE.symm e with((⟨⟨i,j⟩,_⟩|⟨⟨i,j⟩,_⟩)|⟨c,hc_⟩)<;>cases b<;>intro qr
  · exact Ez (cA (fun v:zD k=>v.1.1.1) qr) (by simp[zy,qi,zq])
  · exact Ez (cA (fun v:zD k=>v.1.1.1) qr) (by simp[zy,qi,zq])
  · exact Ez (cA (fun v:zD k=>v.1.2.1) qr) (by simp[zy,qi,zq])
  · exact Ez (cA (fun v:zD k=>v.1.2.1) qr) (by simp[zy,qi,zq])
  · rcases c with _|_|_|_|c<;>
      first|omega|exact Ez (cA (fun v:zD k=>v.1.1.1) qr) (by simp[zy,qi,zq])
  · rcases c with _|_|_|_|c<;>
      first|omega|exact Ez (cA (fun v:zD k=>v.1.1.1) qr) (by simp[zy,qi,zq])
 have YQ:K.IsSimple3ConnectedPolyhedral:={
   loop_free:=ji
   no_parallel_edges:=fun _ _ hs hd=>zc.qnp1 S (fun v=>by
     have Km:=List.Nodup.map eV.injective (yD (eV.symm v))
     simpa only[S,C4,Function.comp_def,yN,Z1,dartRev,Equiv.coe_fn_mk,
      Equiv.symm_apply_apply] using Km) hs hd
   min_degree_three:=Zb
   simple_outer:=fun d₁ d₂ h₁ h₂ hs=>zc.qfi1 S none
    (by
       have Km:=List.Nodup.map eV.injective (yf none)
       simpa only[S,C4,Function.comp_def,yN,Z1,Zi,Option.map_none,
        Equiv.symm_apply_apply] using Km) h₁ h₂ hs
   three_connected:=⟨by
    change 4≤Fintype.card (zD k);rw[H]
    have:4*4≤(2*k+2)*(2*k+2):=Nat.mul_le_mul (by omega) (by omega);omega,
    fun a b u v ua ub va vb=>by
     have hp:=y5 (eV.symm a) (eV.symm b) (eV.symm u) (eV.symm v)
      (fun h=>ua (by simpa using cA eV h))
      (fun h=>ub (by simpa using cA eV h))
      (fun h=>va (by simpa using cA eV h))
      (fun h=>vb (by simpa using cA eV h))
     have I:∀ x y,Am (fun p q:zD k=>p≠eV.symm a∧p≠eV.symm b∧q≠eV.symm a∧q≠eV.symm b∧yR p q) x y->
      q1 K a b (eV x) (eV y):=by
      intro x y h;induction h with
      | refl=>exact D5
      | tail _ Qe ih=>
       rcases Qe with⟨h1,h2,h3,h4,d,rfl,rfl⟩
       exact D4 ih
        ⟨fun h=>h1 (by simpa using cA eV.symm h),fun h=>h2 (by simpa using cA eV.symm h),
           fun h=>h3 (by simpa using cA eV.symm h),
           fun h=>h4 (by simpa using cA eV.symm h),
           ⟨Z1 d,by simp[K,zc.qtd,S,yN,Z1],by simp[K,zc.qtd,S,PlanarDiskComplex.dst,dartRev,yN,Z1]⟩⟩
     simpa only[q1,Equiv.apply_symm_apply] using I _ _ hp⟩}
 let fc:Fn K.numFaces:=eF (⟨k,by omega⟩,⟨k,by omega⟩)
 have O:K.HasInteriorDualDepth fc k:=by
  have T:∀ s,s≤k->∀ o:Op (Fn K.numFaces),K.DualReachWithin s (some fc) o->∃ p:qP k,o=some (eF p)∧
     k≤p.1.1+s∧p.1.1≤k+s∧k≤p.2.1+s∧p.2.1≤k+s:=by
   intro s;induction s with
   | zero=>
    intro _ o ho;cases ho
    exact⟨(⟨k,by omega⟩,⟨k,by omega⟩),rfl,by dsimp;omega,by dsimp;omega,by dsimp;omega,
           by dsimp;omega⟩
   | succ s ih=>
    intro a8 o ho;rcases ho with jO|⟨c,jO,⟨e,b⟩,h1,h2⟩
    · obtain⟨p,rfl,a1,a2,a3,a4⟩:=ih (by omega) o jO;exact⟨p,rfl,by omega,by omega,by omega,by omega⟩
    · obtain⟨p,rfl,a1,a2,a3,a4⟩:=ih (by omega) c jO
      have XC:zK hk (eE.symm e,b)=some p:=by
       have:XM (zK hk (eE.symm e,b))=some (eF p):=h1
       cases h:zK hk (eE.symm e,b) with
       | none=>rw[h] at this;cases this
       | some q=>rw[h] at this;exact cA some (eF.injective (Au this))
      obtain⟨q,hq,b1,b2,b3,b4⟩:=rDs hk a8 (eE.symm e,b) p XC a1 a2 a3 a4
      exact⟨q,h2.symm.trans (by change XM (zK hk (eE.symm e,!b))=_;rw[hq];rfl),b1,b2,b3,b4⟩
  intro hbad;obtain⟨_,h,_⟩:=T k (Ej k) none hbad;cases h
 obtain⟨R,hg,hl,hp,hf⟩:=Vh hk S eE eF (fun _=>rfl) (fun _=>rfl) (fun _=>rfl)
 exact⟨K,fc,R,Yg,YQ,O,hg,hl,hp,hf⟩

end Helpers

/-! ## Exported public theorems resolving MathOverflow 339522 -/

/-- **Elementary Subdivision Equivalence**: a planar disk complex `K` admits an edge-subdivided
reduced one-relator realization if and only if it admits a genuine valence-2 combinatorial
edge-subdivision `IsEdgeSubdivision K E` with an unsubdivided `ElementaryOneRelatorDiagram E`. -/
theorem elementarySubdivision_iff_realizable (K : PlanarDiskComplex) :
    K.IsOneRelatorRealizable ↔
      ∃ E : PlanarDiskComplex,
        Nonempty (IsEdgeSubdivision K E) ∧ Nonempty (ElementaryOneRelatorDiagram E) :=
  pElS K

/--
info: 'Mathoverflow339522.elementarySubdivision_iff_realizable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
set_option linter.hashCommand false in
#print axioms elementarySubdivision_iff_realizable

/-- **Farkas Equal-Perimeter Criterion**: a planar disk complex `K` admits positive integer edge
lengths giving every bounded 2-cell the same total perimeter (and in particular every reduced
one-relator realization induces one) if and only if `K` carries no zero-mean rational face weight
with nonnegative edge loads and at least one strictly positive edge load. -/
theorem isEqualPerimeterAdmissible_iff_no_farkas (K : PlanarDiskComplex) :
    (K.IsOneRelatorRealizable → K.IsEqualPerimeterAdmissible) ∧
      (K.IsEqualPerimeterAdmissible ↔ ¬ K.HasFarkasPerimeterObstruction) :=
  ⟨fun ⟨R⟩ => ⟨realizable_to_equalPerimeter R⟩, equalPerimeter_iff_no_farkas_proof K⟩

/--
info: 'Mathoverflow339522.isEqualPerimeterAdmissible_iff_no_farkas' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
set_option linter.hashCommand false in
#print axioms isEqualPerimeterAdmissible_iff_no_farkas

/-- **Cubic 3-Polytope Equal-Perimeter Counterexample**: there exists a 24-vertex, 36-edge, 13-face
cubic (3-regular) simple vertex-3-connected planar polyhedral disk complex satisfying Weinbaum's
condition that carries an explicit Farkas perimeter obstruction and is therefore neither
equal-perimeter admissible nor one-relator realizable. -/
theorem cubicPolyhedral_perimeter_counterexample :
    ∃ K : PlanarDiskComplex,
      K.numVertices = 24 ∧ K.numEdges = 36 ∧ K.numFaces = 13 ∧
        K.IsWeinbaumDiskShape ∧ K.IsSimple3ConnectedPolyhedral ∧ K.IsCubic ∧
        K.HasFarkasPerimeterObstruction ∧
        ¬ K.IsEqualPerimeterAdmissible ∧ ¬ K.IsOneRelatorRealizable :=
  ⟨cTD, pCbC⟩

/--
info: 'Mathoverflow339522.cubicPolyhedral_perimeter_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
set_option linter.hashCommand false in
#print axioms cubicPolyhedral_perimeter_counterexample

/-- **Exact Universal Trivalent-Vertex Lower Bound**: in every reduced one-relator realization of
any planar disk complex `K` (over any free-group rank and any cyclically reduced relator, primitive
or proper power), at every interior trivalent vertex with incident edge lengths `x, y, z ≥ 1` and
`m = min x (min y z)`, the relator length satisfies `R.relLen ≥ trivalentMinRelatorLength m`, i.e.,
`R.relLen ≥ 3m + 2` for `m ∈ {1, 2, 3}` and `R.relLen ≥ 3m + 3` for all `m ≥ 4`. -/
theorem trivalent_vertex_exact_lower_bound {K : PlanarDiskComplex} (R : OneRelatorRealization K)
    {v : Fin K.numVertices} {d₀ d₁ d₂ : Fin K.numEdges × Bool}
    (hlink : K.IsInteriorTrivalentLink v d₀ d₁ d₂) :
    let m := min (R.edgeLen d₀.1) (min (R.edgeLen d₁.1) (R.edgeLen d₂.1))
    1 ≤ m ∧ trivalentMinRelatorLength m ≤ R.relLen :=
  (pTvB R hlink).1

/--
info: 'Mathoverflow339522.trivalent_vertex_exact_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
set_option linter.hashCommand false in
#print axioms trivalent_vertex_exact_lower_bound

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
            R.edgeLen d₀.1 = m ∧ R.edgeLen d₁.1 = m ∧ R.edgeLen d₂.1 = m :=
  ⟨fun _ hK R => pTt5 hK R, fun m hm => by
    obtain ⟨R, hg, hp, hl, h3, h4, h5⟩ := pTvS m hm
    exact ⟨tDk, 3, (3, true), (4, true), (5, true), R, tetraDisk_isTetrahedral,
      tetraDisk_trivalentLink, hg, hp, hl, h3, h4, h5⟩⟩

/--
info: 'Mathoverflow339522.trivalent_vertex_exact_sharpness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
set_option linter.hashCommand false in
#print axioms trivalent_vertex_exact_sharpness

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
    R.edgeLen d₀.1 + R.edgeLen d₁.1 + R.edgeLen d₂.1 + 2 ≤ R.relLen :=
  (pTvB R hlink).2 f₀ f₁ f₂ hf₀ hf₁ hf₂ h₀₁ h₁₂

/--
info: 'Mathoverflow339522.trivalent_cooriented_spoke_sum_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
set_option linter.hashCommand false in
#print axioms trivalent_cooriented_spoke_sum_bound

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
  obtain ⟨R, hg, hp, hl, h3, h4, h5, h45, hgt⟩ := pTvM k hk
  exact ⟨tDk, 3, (3, true), (4, true), (5, true), R, tetraDisk_isTetrahedral,
    tetraDisk_trivalentLink, hg, hp, hl, h3, h4, h5, h45, hgt⟩

/--
info: 'Mathoverflow339522.trivalent_mixed_spoke_sum_separation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
set_option linter.hashCommand false in
#print axioms trivalent_mixed_spoke_sum_separation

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
  obtain ⟨hV, hE, hF, hW, hP, ⟨W, hWp⟩, hno⟩ := pBpS M hM
  exact ⟨sLd M (by omega), hV, hE, hF, hW, hP, ⟨W, hWp⟩, ⟨W⟩, hno⟩

/--
info: 'Mathoverflow339522.beyondPerimeter_steinitz_infinite_family' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
set_option linter.hashCommand false in
#print axioms beyondPerimeter_steinitz_infinite_family

/-- **Disproof of the One-Relator Circle-Packing Question (MathOverflow 339522)**: it is false that
every Weinbaum-admissible planar disk complex is realized as the valence-2-suppressed shape of a
reduced one-relator disk diagram; indeed the claim already fails among simple, vertex-3-connected,
equal-perimeter-admissible planar polyhedral disk complexes. -/
theorem not_mathoverflow_339522 :
    ¬ (∀ K : PlanarDiskComplex, K.IsWeinbaumDiskShape → K.IsOneRelatorRealizable) ∧
      ∃ K : PlanarDiskComplex,
        K.IsWeinbaumDiskShape ∧ K.IsSimple3ConnectedPolyhedral ∧
          K.IsEqualPerimeterAdmissible ∧ ¬ K.IsOneRelatorRealizable := by
  obtain ⟨K, _, _, _, hW, hP, _, hEq, hno⟩ :=
    beyondPerimeter_steinitz_infinite_family 6 (Nat.le_refl 6)
  exact ⟨fun hall => hno (hall K hW), K, hW, hP, hEq, hno⟩

/--
info: 'Mathoverflow339522.not_mathoverflow_339522' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
set_option linter.hashCommand false in
#print axioms not_mathoverflow_339522

/-- **Positive One-Relator Circle-Packing Theorem for Single-Internal-Arc Complexes**: every
Weinbaum-admissible planar disk complex whose bounded 2-cells each meet the outer boundary and have
a single (possibly empty) contiguous arc of internal boundary darts admits a co-oriented reduced
realization over a 2-generator primitive cyclically reduced relator. -/
theorem singleInternalArc_twoGenerator_realizable (K : PlanarDiskComplex)
    (hW : K.IsWeinbaumDiskShape) (hArc : K.HasSingleInternalArcFaces) :
    K.IsTwoGenPrimitiveRealizable :=
  pSiA K hW hArc

/--
info: 'Mathoverflow339522.singleInternalArc_twoGenerator_realizable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
set_option linter.hashCommand false in
#print axioms singleInternalArc_twoGenerator_realizable

/-- **Wheel-Disk 2-Generator Primitive Realizability**: for every `N ≥ 3`, the `N`-wheel disk `W_N`
admits a co-oriented reduced realization over a 2-generator primitive cyclically reduced relator. -/
theorem wheelDisk_twoGenerator_realizable (N : ℕ) (hN : 3 ≤ N) :
    ∃ K : PlanarDiskComplex, K.IsWheelDisk N ∧ K.IsTwoGenPrimitiveRealizable :=
  let h := pWhP N hN
  ⟨wDk N hN, h.1, h.2.2⟩

/--
info: 'Mathoverflow339522.wheelDisk_twoGenerator_realizable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
set_option linter.hashCommand false in
#print axioms wheelDisk_twoGenerator_realizable

/-- **Arbitrary Interior Dual Depth on Simple 3-Connected Polyhedral Disks**: for every `k ≥ 1`,
there exists a Weinbaum-admissible, simple, vertex-3-connected planar polyhedral disk complex with
a bounded 2-cell of interior dual depth `k` admitting a co-oriented reduced realization over a
4-letter 2-generator primitive cyclically reduced relator. -/
theorem arbitraryInteriorDepth_polyhedral_realizable (k : ℕ) (hk : 1 ≤ k) :
    ∃ (K : PlanarDiskComplex) (f : Fin K.numFaces) (R : OneRelatorRealization K),
      K.IsWeinbaumDiskShape ∧ K.IsSimple3ConnectedPolyhedral ∧ K.HasInteriorDualDepth f k ∧
        R.numGens = 2 ∧ R.relLen = 4 ∧ IsPrimitiveWord R.relator ∧
        (∀ g : Fin K.numFaces, R.faceOrient g = true) :=
  pAdP k hk

/--
info: 'Mathoverflow339522.arbitraryInteriorDepth_polyhedral_realizable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
set_option linter.hashCommand false in
#print axioms arbitraryInteriorDepth_polyhedral_realizable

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
          IsPrimitiveWord R.relator ∧ IsPositiveWord R.relator) :=
  ⟨fun _ h => pPrB h,
   fun k =>
     let hw := pWhP (2 * k + 3) (by omega)
     ⟨wDk (2 * k + 3) (by omega), hw.1, hw.2.2, pOwN k⟩,
   let ⟨ho, R, hR⟩ := pOcP
   ⟨oDk, R, ho, hR⟩⟩

/--
info: 'Mathoverflow339522.positiveRelator_bipartiteDual_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
set_option linter.hashCommand false in
#print axioms positiveRelator_bipartiteDual_dichotomy

end Mathoverflow339522

end
