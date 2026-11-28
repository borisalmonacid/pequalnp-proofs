import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_58894 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2181818 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.not, [0]⟩, ⟨.or, [3, 1]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [10, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 12]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [14, 0]⟩, ⟨.not, [11]⟩, ⟨.and, [16, 9]⟩, ⟨.and, [15, 11]⟩, ⟨.or, [13, 18]⟩, ⟨.or, [19, 17]⟩], 20⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
