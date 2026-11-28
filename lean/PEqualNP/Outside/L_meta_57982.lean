import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_57982 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2181685 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [0, 2]⟩, ⟨.and, [5, 1]⟩, ⟨.or, [7, 0]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [2, 3]⟩, ⟨.not, [5]⟩, ⟨.not, [11]⟩, ⟨.and, [13, 12]⟩, ⟨.or, [15, 8]⟩, ⟨.not, [12]⟩, ⟨.and, [16, 14]⟩], 18⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
