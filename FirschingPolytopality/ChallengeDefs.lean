module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Fin
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.Logic.Relation

/-!
# Shared Core Definitions for Polytopality of Firsching's Sphere `F374225`

Minimal Mathlib-only definitions referenced by the headline theorems in `Challenge.lean`.
Keep imports and declarations byte-identical with `Challenge.lean`.
-/

set_option autoImplicit false

@[expose] public section

namespace FirschingPolytopality

/-- The 54 sorted tetrahedral facets of Firsching's 12-vertex neighborly 3-sphere `F374225`,
verbatim from M. Firsching, *Math. Program.* 166 (2017), Theorem 21(iv) (`arXiv:1508.02531v2`). -/
def f374225FacetTuples : List (Fin 12 × Fin 12 × Fin 12 × Fin 12) :=
  [ (0, 1, 4, 8), (0, 1, 4, 10), (0, 1, 8, 9), (0, 1, 9, 10), (0, 2, 3, 6),
    (0, 2, 3, 11), (0, 2, 4, 9), (0, 2, 4, 11), (0, 2, 6, 7), (0, 2, 7, 9),
    (0, 3, 6, 7), (0, 3, 7, 9), (0, 3, 9, 11), (0, 4, 5, 8), (0, 4, 5, 9),
    (0, 4, 10, 11), (0, 5, 8, 9), (0, 9, 10, 11), (1, 2, 3, 4), (1, 2, 3, 8),
    (1, 2, 4, 5), (1, 2, 5, 8), (1, 3, 4, 11), (1, 3, 8, 11), (1, 4, 5, 8),
    (1, 4, 10, 11), (1, 6, 7, 9), (1, 6, 7, 10), (1, 6, 8, 9), (1, 6, 8, 10),
    (1, 7, 9, 10), (1, 8, 10, 11), (2, 3, 4, 11), (2, 3, 5, 6), (2, 3, 5, 10),
    (2, 3, 8, 10), (2, 4, 5, 6), (2, 4, 6, 7), (2, 4, 7, 9), (2, 5, 8, 10),
    (3, 5, 6, 11), (3, 5, 10, 11), (3, 6, 7, 11), (3, 7, 9, 11), (3, 8, 10, 11),
    (4, 5, 6, 7), (4, 5, 7, 9), (5, 6, 7, 8), (5, 6, 8, 10), (5, 6, 10, 11),
    (5, 7, 8, 9), (6, 7, 8, 9), (6, 7, 10, 11), (7, 9, 10, 11) ]

/-- Convert a 4-tuple of vertices to a 4-element `Finset (Fin 12)`. -/
def quadFinset (t : Fin 12 × Fin 12 × Fin 12 × Fin 12) : Finset (Fin 12) :=
  {t.1, t.2.1, t.2.2.1, t.2.2.2}

/-- The set of 54 tetrahedral facets of Firsching's 12-vertex neighborly 3-sphere `F374225`. -/
def f374225Facets : Finset (Finset (Fin 12)) :=
  (f374225FacetTuples.map quadFinset).toFinset

/-- The set of 2-element edges contained in facets of `F374225`. -/
def f374225Edges : Finset (Finset (Fin 12)) :=
  (Finset.powersetCard 2 (Finset.univ : Finset (Fin 12))).filter
    (fun E ↦ ∃ F ∈ f374225Facets, E ⊆ F)

/-- The set of 3-element ridges contained in facets of `F374225`. -/
def f374225Ridges : Finset (Finset (Fin 12)) :=
  (Finset.powersetCard 3 (Finset.univ : Finset (Fin 12))).filter
    (fun R ↦ ∃ F ∈ f374225Facets, R ⊆ F)

/-- Two distinct facets of `F374225` are ridge-adjacent if they share a 3-element ridge. -/
def RidgeAdjacent (F G : Finset (Fin 12)) : Prop :=
  F ∈ f374225Facets ∧ G ∈ f374225Facets ∧ F ≠ G ∧ (F ∩ G).card = 3

/-- The affine hyperplane `{x ∈ ℝ^4 | φ x = c}` defined by a linear functional `φ` and level `c`. -/
def hyperplane (φ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) : Set (Fin 4 → ℝ) :=
  {x : Fin 4 → ℝ | φ x = c}

/-- A nontrivial supporting hyperplane of `P ⊆ ℝ^4`: `φ ≠ 0`, `H` meets `P`, and `P` lies in one
closed half-space of `H`. -/
def IsSupportingHyperplane (P : Set (Fin 4 → ℝ)) (φ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) : Prop :=
  φ ≠ 0 ∧ (∃ x ∈ P, φ x = c) ∧ ((∀ x ∈ P, φ x ≤ c) ∨ (∀ x ∈ P, c ≤ φ x))

/-- A strict supporting hyperplane of `P ⊆ ℝ^4`: a supporting hyperplane that does not contain all
of `P`. -/
def IsStrictSupportingHyperplane (P : Set (Fin 4 → ℝ)) (φ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) : Prop :=
  IsSupportingHyperplane P φ c ∧ ∃ x ∈ P, φ x ≠ c

/-- A 12-point configuration `p : Fin 12 → (Fin 4 → ℝ)` is a **simplicial 4-polytope realization**
of a 4-uniform facet family `facets : Finset (Finset (Fin 12))` when its convex hull
`P := convexHull ℝ (Set.range p) ⊆ ℝ^4` is a full-dimensional simplicial 4-polytope in strict
general position whose vertices are `Set.range p` and whose 3-dimensional faces (facets) are in
exact bijection with `facets`:
1. `p` is injective, every 5-element and every 4-element subset is affinely independent, every
   nontrivial hyperplane contains at most `4` vertices, and `affineSpan ℝ P = ⊤`.
2. `Set.extremePoints ℝ P = Set.range p`.
3. Every `F ∈ facets` has cardinality `4` and spans a strict supporting hyperplane `H` of `P`
   with `φ (p u) = c` on `F`, `φ (p v) < c` off `F`, `P ∩ H = convexHull ℝ (p '' F)`, and
   affinely independent vertices `p '' F`.
4. A 4-element subset `F ⊆ Fin 12` lies in `facets` iff some nontrivial hyperplane through
   `p '' F` leaves all `8` remaining vertices strictly on one side.
5. Every nontrivial supporting hyperplane `H` of `P` meets `Set.range p` in at most `4` vertices
   `S` with `P ∩ H = convexHull ℝ (p '' S)`, and whenever `4 ≤ S.card` (a facet-supporting
   hyperplane) there is a unique `F ∈ facets` with `H ∩ Set.range p = p '' F` and
   `P ∩ H = convexHull ℝ (p '' F)`. -/
def IsSimplicial4PolytopeRealization
    (facets : Finset (Finset (Fin 12))) (p : Fin 12 → (Fin 4 → ℝ)) : Prop :=
  let P := convexHull ℝ (Set.range p)
  Function.Injective p ∧
  (∀ S : Finset (Fin 12), S.card = 5 → AffineIndependent ℝ (fun i : S ↦ p i)) ∧
  (∀ F : Finset (Fin 12), F.card = 4 → AffineIndependent ℝ (fun i : F ↦ p i)) ∧
  (∀ (φ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) (c : ℝ), φ ≠ 0 →
    (Finset.univ.filter (fun i : Fin 12 ↦ φ (p i) = c)).card ≤ 4) ∧
  affineSpan ℝ P = ⊤ ∧
  Set.extremePoints ℝ P = Set.range p ∧
  (∀ F ∈ facets, F.card = 4 ∧
    ∃ (φ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) (c : ℝ),
      IsStrictSupportingHyperplane P φ c ∧
      (∀ u ∈ F, φ (p u) = c) ∧
      (∀ v ∉ F, φ (p v) < c) ∧
      P ∩ hyperplane φ c = convexHull ℝ (p '' (F : Set (Fin 12))) ∧
      AffineIndependent ℝ (fun i : F ↦ p i)) ∧
  (∀ F : Finset (Fin 12), F.card = 4 →
    ((∃ (φ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) (c : ℝ),
      φ ≠ 0 ∧ (∀ u ∈ F, φ (p u) = c) ∧
      ((∀ v ∉ F, φ (p v) < c) ∨ (∀ v ∉ F, c < φ (p v)))) ↔
    F ∈ facets)) ∧
  (∀ (φ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) (c : ℝ),
    IsSupportingHyperplane P φ c →
    let S := Finset.univ.filter (fun i : Fin 12 ↦ φ (p i) = c)
    S.card ≤ 4 ∧
    hyperplane φ c ∩ Set.range p = p '' (S : Set (Fin 12)) ∧
    P ∩ hyperplane φ c = convexHull ℝ (p '' (S : Set (Fin 12)))) ∧
  (∀ (φ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) (c : ℝ),
    IsSupportingHyperplane P φ c →
    4 ≤ (Finset.univ.filter (fun i : Fin 12 ↦ φ (p i) = c)).card →
    ∃! F : Finset (Fin 12),
      F ∈ facets ∧
      hyperplane φ c ∩ Set.range p = p '' (F : Set (Fin 12)) ∧
      P ∩ hyperplane φ c = convexHull ℝ (p '' (F : Set (Fin 12))))

end FirschingPolytopality
