import PEqualNP.Defs
import Mathlib.Data.Nat.Digits.Lemmas

namespace PEqualNP.Outside.L_gct_127

lemma step (n : ℕ) : (Nat.digits 2 n).sum = n % 2 + (Nat.digits 2 (n / 2)).sum := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    simp
  · rw [Nat.digits_def' (by norm_num : 1 < 2) h, List.sum_cons]

lemma succ_le (n : ℕ) : (Nat.digits 2 (n + 1)).sum ≤ (Nat.digits 2 n).sum + 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [step (n + 1), step n]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have h1 : (n + 1) % 2 = 1 := by omega
      have h2 : (n + 1) / 2 = n / 2 := by omega
      rw [h1, h2, h]
      omega
    · have h1 : (n + 1) % 2 = 0 := by omega
      have h2 : (n + 1) / 2 = n / 2 + 1 := by omega
      rw [h1, h2, h]
      have := ih (n / 2) (by omega)
      omega

lemma sub_add : ∀ s a b : ℕ, a + b = s →
    (Nat.digits 2 (a + b)).sum ≤ (Nat.digits 2 a).sum + (Nat.digits 2 b).sum := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro a b hs
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      simp
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb
      simp
    have rec_ := ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) rfl
    rw [step (a + b), step a, step b]
    by_cases carry : a % 2 + b % 2 < 2
    · have h1 : (a + b) % 2 = a % 2 + b % 2 := by omega
      have h2 : (a + b) / 2 = a / 2 + b / 2 := by omega
      rw [h1, h2]
      omega
    · have h1 : (a + b) % 2 = 0 := by omega
      have h2 : (a + b) / 2 = a / 2 + b / 2 + 1 := by omega
      rw [h1, h2]
      have := succ_le (a / 2 + b / 2)
      omega

end PEqualNP.Outside.L_gct_127

theorem PEqualNP.Outside.L_gct_127 : ∀ a b : ℕ, (Nat.digits 2 (a + b)).sum ≤ (Nat.digits 2 a).sum + (Nat.digits 2 b).sum := by
  intro a b
  exact PEqualNP.Outside.L_gct_127.sub_add (a + b) a b rfl
