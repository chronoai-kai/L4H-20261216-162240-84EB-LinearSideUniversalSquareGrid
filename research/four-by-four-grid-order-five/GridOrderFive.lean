import OrderFive

namespace OrderFive

private theorem sites_on_grid {s : ℕ} {P : Finset Pt45} (large : 4 ≤ s)
    (grid : grid45 s s P) : ∀ i, sites i ∈ P := by
  intro i
  apply (grid _).mpr
  fin_cases i
  · refine ⟨⟨0, by omega⟩, ⟨0, by omega⟩, ?_, ?_⟩ <;>
      norm_num [sites, WithLp.toLp]
  · refine ⟨⟨0, by omega⟩, ⟨2, by omega⟩, ?_, ?_⟩ <;>
      norm_num [sites, WithLp.toLp]
  · refine ⟨⟨1, by omega⟩, ⟨1, by omega⟩, ?_, ?_⟩ <;>
      norm_num [sites, WithLp.toLp]
  · refine ⟨⟨2, by omega⟩, ⟨1, by omega⟩, ?_, ?_⟩ <;>
      norm_num [sites, WithLp.toLp]
  · refine ⟨⟨3, by omega⟩, ⟨1, by omega⟩, ?_, ?_⟩ <;>
      norm_num [sites, WithLp.toLp]

/-- The integer square grid of side four is universal for order five. -/
theorem square_grid_universal_order_five {s : ℕ} {P : Finset Pt45}
    (large : 4 ≤ s) (grid : grid45 s s P) : universal45 5 P := by
  let Q : Finset Pt45 := Finset.univ.map ⟨sites, sitesInjective⟩
  have universal : universal45 5 Q := by
    intro G planar
    obtain ⟨u,v,distinct,missing⟩ := missing_edge_of_planar planar
    obtain ⟨p, drawing, limits⟩ := drawing_on_sites_of_missing_edge G ⟨u,v,distinct,missing⟩
    exact ⟨p, drawing, limits⟩
  intro G planar
  obtain ⟨p,drawing,inQ⟩ := universal G planar
  refine ⟨p,drawing,?_⟩
  intro i
  obtain ⟨j,_,eq⟩ := Finset.mem_map.mp (inQ i)
  exact eq ▸ sites_on_grid large grid j

end OrderFive

#print axioms OrderFive.square_grid_universal_order_five
