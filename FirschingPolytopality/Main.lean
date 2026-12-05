module

public import FirschingPolytopality.ChallengeDefs
public import FirschingPolytopality.Realization

/-!
# Headline Theorems for Polytopality of Firsching's Sphere `F374225`

This module proves the two Palomar Comparator-checked headline theorems from `Challenge.lean`:
* `firsching_f374225_polytopal`: existence of a 12-vertex integer realization in `[-70794, 70794]^4`
  whose real embedding realizes `f374225Facets` as the exact boundary complex of a full-dimensional
  simplicial convex 4-polytope in `ℝ^4` in strict general position;
* `f374225_combinatorial_pseudomanifold`: `f374225Facets` is a 2-neighborly closed
  3-pseudomanifold on 12 vertices (`54` facets, `66` edges, `108` ridges each in exactly `2`
  facets, connected dual facet-ridge graph).

It also exports the explicit-witness theorem `f374225Point_realizes_f374225`.
-/

set_option autoImplicit false

@[expose] public section

namespace FirschingPolytopality

/-- Explicit-witness polytopality theorem: the 12 integer vertices `f374225Point` realize
`f374225Facets` as the exact boundary complex of a full-dimensional simplicial 4-polytope in `ℝ^4`
in strict general position. -/
theorem f374225Point_realizes_f374225 :
    IsSimplicial4PolytopeRealization f374225Facets f374225Point :=
  ⟨f374225Point_injective,
   f374225_affineIndependent_five,
   f374225_affineIndependent_four,
   f374225_hyperplane_card_le_four,
   f374225_full_dimensional,
   f374225_extremePoints_eq_range,
   fun _ hF ↦ ⟨card_eq_four_of_mem_f374225Facets hF, f374225_facet_realized hF⟩,
   f374225_fourSubset_oneSided_iff,
   f374225_supportingHyperplane_face_eq_convexHull,
   f374225_supportingHyperplane_four_vertices_unique_facet⟩

/-- **Polytopality of Firsching's Neighborly 3-Sphere `F374225`**
(settling M. Firsching, *Math. Program.* 166 (2017), Theorem 21(iv) and the first half of
Question 4): there exist 12 integer points `pInt : Fin 12 → Fin 4 → ℤ` with coordinates in
`[-70794, 70794]` whose real embedding `fun i k ↦ (pInt i k : ℝ)` realizes `f374225Facets` as the
exact boundary complex of a full-dimensional simplicial convex 4-polytope in `ℝ^4` in strict
general position. -/
theorem firsching_f374225_polytopal :
    ∃ pInt : Fin 12 → Fin 4 → ℤ,
      (∀ (i : Fin 12) (k : Fin 4), |pInt i k| ≤ 70794) ∧
      IsSimplicial4PolytopeRealization f374225Facets (fun i k ↦ (pInt i k : ℝ)) :=
  ⟨f374225IntPoint, f374225IntPoint_abs_le, f374225Point_realizes_f374225⟩

/-- **Combinatorial Structure of `F374225`**:
`f374225Facets` is a 2-neighborly closed 3-pseudomanifold on 12 vertices with `54` four-element
facets, all `66 = C(12, 2)` edges, `108` three-element ridges each belonging to exactly two facets,
and a connected dual facet-ridge graph. -/
theorem f374225_combinatorial_pseudomanifold :
    f374225Facets.card = 54 ∧
    (∀ F ∈ f374225Facets, F.card = 4) ∧
    (∀ u v : Fin 12, u ≠ v → ∃ F ∈ f374225Facets, u ∈ F ∧ v ∈ F) ∧
    f374225Edges.card = 66 ∧
    (∀ R : Finset (Fin 12), R.card = 3 → (∃ F ∈ f374225Facets, R ⊆ F) →
      (f374225Facets.filter (fun F ↦ R ⊆ F)).card = 2) ∧
    f374225Ridges.card = 108 ∧
    (∀ F ∈ f374225Facets, ∀ G ∈ f374225Facets, Relation.ReflTransGen RidgeAdjacent F G) :=
  ⟨f374225Facets_card,
   fun _ hF ↦ card_eq_four_of_mem_f374225Facets hF,
   f374225_two_neighborly,
   f374225Edges_card,
   ridge_in_exactly_two_facets,
   f374225Ridges_card,
   f374225_facet_graph_connected⟩

end FirschingPolytopality
