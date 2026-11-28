import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_56850 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2164138 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [2, 4]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [4, 2]⟩, ⟨.or, [8, 3]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [10, 5]⟩, ⟨.or, [5, 11]⟩, ⟨.not, [13]⟩, ⟨.or, [14, 0]⟩, ⟨.not, [12]⟩, ⟨.and, [12, 15]⟩], 17⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
