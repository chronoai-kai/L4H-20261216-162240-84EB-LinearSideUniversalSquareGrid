import OrderedFanObstruction
import RadialOrder
import NonedgeDrawing
import Mathlib.Data.Set.PowersetCard

namespace OrderFive

open UniversalSets

private theorem reindexCompleteDrawing {G : SimpleGraph (Fin 5)} {p : Fin 5 → Pt45}
    (drawing : Drawing45 G p) (complete : ∀ u v, u ≠ v → G.Adj u v)
    {labels : Fin 5 → Fin 5} (injective : Function.Injective labels) :
    Drawing45 G (p ∘ labels) := by
  refine ⟨drawing.1.comp injective, ?_⟩
  intro u v x y uv xy distinct q onSegments
  have distinctMapped : s(labels u,labels v) ≠ s(labels x,labels y) := by
    intro eq
    apply distinct
    rcases Sym2.eq_iff.mp eq with eq | eq
    · exact Sym2.eq_iff.mpr (Or.inl ⟨injective eq.1, injective eq.2⟩)
    · exact Sym2.eq_iff.mpr (Or.inr ⟨injective eq.1, injective eq.2⟩)
  obtain ⟨w, ⟨onLeft,onRight⟩, hit⟩ := drawing.2 (labels u) (labels v) (labels x) (labels y)
    (complete _ _ (injective.ne uv.ne)) (complete _ _ (injective.ne xy.ne)) distinctMapped onSegments
  have surjective : Function.Surjective labels := Finite.injective_iff_surjective.mp injective
  obtain ⟨i, rfl⟩ := surjective w
  refine ⟨i, ⟨?_, ?_⟩, hit⟩
  · simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, injective.eq_iff] using onLeft
  · simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, injective.eq_iff] using onRight

/-- Every planar graph on five vertices has a distinct nonadjacent pair. -/
theorem missing_edge_of_planar {G : SimpleGraph (Fin 5)} (planar : planar45 G) :
    ∃ u v, u ≠ v ∧ ¬ G.Adj u v := by
  classical
  by_contra! complete
  obtain ⟨p, strict⟩ := planar
  obtain ⟨labels, injective, fan⟩ := exists_ordered_fan strict complete
  apply complete_graph_cannot_draw_ordered_fan
    (reindexCompleteDrawing strict.1 complete injective) complete fan
  intro a b c _ ab bc
  exact no_collinear_triple_in_complete_strict_drawing strict complete
    (injective.ne ab.ne) (injective.ne (ab.trans bc).ne) (injective.ne bc.ne)

end OrderFive

#print axioms OrderFive.missing_edge_of_planar
