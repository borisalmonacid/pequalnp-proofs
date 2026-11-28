import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_55602 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4378042 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.not, [3]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [4, 0]⟩, ⟨.and, [8, 3]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [8]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [9, 13]⟩, ⟨.and, [11, 2]⟩, ⟨.or, [15, 14]⟩], 16⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
