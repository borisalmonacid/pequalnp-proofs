import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_55532 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4311992 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨⟨[⟨.or, [5, 4]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [4, 0]⟩, ⟨.or, [8, 3]⟩, ⟨.or, [8, 10]⟩, ⟨.not, [12]⟩, ⟨.and, [9, 13]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [14, 15]⟩], 16⟩, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo]
