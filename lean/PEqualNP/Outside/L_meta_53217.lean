import PEqualNP.Defs
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace PEqualNP.Outside.L_meta_53217

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

def val (x : List Bool) (g : List Gate) (w : ℕ) : Bool :=
  ((⟨g, 0⟩ : Circuit).wires x).getD w false

def Ok (n : ℕ) (g : List Gate) : Prop :=
  (∀ h ∈ g, (h.op = GateOp.and ∨ h.op = GateOp.or) ∧ h.inputs.length ≤ 2) ∧
  (∀ j (hj : j < g.length), ∀ i ∈ (g[j]).inputs, i < n + j)

def Ext (n : ℕ) (g g' : List Gate) : Prop :=
  Ok n g' ∧ g.length ≤ g'.length ∧ ∀ x : List Bool, x.length = n → ∀ w < n + g.length, val x g' w = val x g w

lemma wires_snoc (x : List Bool) (g : List Gate) (h : Gate) :
    (⟨g ++ [h], 0⟩ : Circuit).wires x =
      (⟨g, 0⟩ : Circuit).wires x ++ [h.op.eval (h.inputs.map fun i => val x g i)] := by
  simp [Circuit.wires, val, List.foldl_append]

lemma wires_length (x : List Bool) (g : List Gate) : ((⟨g, 0⟩ : Circuit).wires x).length = x.length + g.length := by
  induction g using List.reverseRecOn with
  | nil => simp [Circuit.wires]
  | append_singleton g h ih => rw [wires_snoc]; simp [ih]; omega

lemma Ext.refl {n g} (h : Ok n g) : Ext n g g := ⟨h, le_rfl, fun _ _ _ _ => rfl⟩

lemma Ext.trans {n g g' g''} (a : Ext n g g') (b : Ext n g' g'') : Ext n g g'' :=
  ⟨b.1, a.2.1.trans b.2.1, fun x hx w hw => by
    rw [b.2.2 x hx w (by have := a.2.1; omega), a.2.2 x hx w hw]⟩

lemma add_gate {n g} (hg : Ok n g) (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (a b : ℕ)
    (ha : a < n + g.length) (hb : b < n + g.length) :
    Ext n g (g ++ [⟨op, [a, b]⟩]) ∧ n + g.length < n + (g ++ [(⟨op, [a, b]⟩ : Gate)]).length ∧
      ∀ x : List Bool, x.length = n → val x (g ++ [⟨op, [a, b]⟩]) (n + g.length) = op.eval [val x g a, val x g b] := by
  refine ⟨⟨⟨?_, ?_⟩, by simp, ?_⟩, by simp, ?_⟩
  · intro h hh
    rcases List.mem_append.1 hh with hh | hh
    · exact hg.1 h hh
    · rw [List.mem_singleton.1 hh]; exact ⟨hop, by simp⟩
  · intro j hj i hi
    by_cases hlt : j < g.length
    · rw [List.getElem_append_left hlt] at hi
      exact hg.2 j hlt i hi
    · have : j = g.length := by simp at hj; omega
      subst this
      simp at hi
      rcases hi with rfl | rfl <;> assumption
  · intro x hx w hw
    unfold val
    rw [wires_snoc, List.getD_append _ _ _ _ (by rw [wires_length, hx]; exact hw)]
  · intro x hx
    have hl : ((⟨g, 0⟩ : Circuit).wires x).length = n + g.length := by rw [wires_length, hx]
    unfold val
    rw [wires_snoc, List.getD_append_right _ _ _ _ (by rw [hl])]
    simp [hl, val]

lemma chain_and {n g} (hg : Ok n g) (acc : ℕ) (l : List ℕ) (ha : acc < n + g.length) (hl : ∀ i ∈ l, i < n) :
    ∃ g' w, Ext n g g' ∧ w < n + g'.length ∧
      ∀ x : List Bool, x.length = n → val x g' w = (val x g acc && l.all (fun i => val x g i)) := by
  induction l generalizing g acc with
  | nil => exact ⟨g, acc, Ext.refl hg, ha, fun x _ => by simp⟩
  | cons i l ih =>
    have hi : i < n + g.length := by have := hl i (by simp); omega
    obtain ⟨e, hw, hv⟩ := add_gate hg GateOp.and (Or.inl rfl) acc i ha hi
    obtain ⟨g', w, e', hw', hv'⟩ := ih e.1 (n + g.length) hw (fun j hj => hl j (by simp [hj]))
    refine ⟨g', w, e.trans e', hw', fun x hx => ?_⟩
    rw [hv' x hx, hv x hx]
    have : l.all (fun j => val x (g ++ [⟨GateOp.and, [acc, i]⟩]) j) = l.all (fun j => val x g j) := by
      rw [Bool.eq_iff_iff]
      simp only [List.all_eq_true]
      constructor <;> intro H j hj
      · rw [← e.2.2 x hx j (by have := hl j (by simp [hj]); omega)]; exact H j hj
      · rw [e.2.2 x hx j (by have := hl j (by simp [hj]); omega)]; exact H j hj
    rw [this]
    simp [GateOp.eval, Bool.and_assoc]

def dnf (x : List Bool) (T : List (List ℕ)) : Bool := T.any (fun t => t.all (fun i => x.getD i false))

lemma val_input (x : List Bool) (g : List Gate) (i : ℕ) (hi : i < x.length) : val x g i = x.getD i false := by
  induction g using List.reverseRecOn with
  | nil => simp [val, Circuit.wires]
  | append_singleton g h ih =>
    unfold val at ih ⊢
    rw [wires_snoc, List.getD_append _ _ _ _ (by rw [wires_length]; omega)]
    exact ih

lemma build_dnf {n g} (hg : Ok n g) (f t : ℕ) (hf : f < n) (ht : t < n) (T : List (List ℕ))
    (hT : ∀ term ∈ T, ∀ i ∈ term, i < n) :
    ∃ g' w, Ext n g g' ∧ w < n + g'.length ∧
      ∀ x : List Bool, x.length = n → x.getD f false = false → x.getD t false = true → val x g' w = dnf x T := by
  induction T generalizing g with
  | nil =>
    refine ⟨g, f, Ext.refl hg, by omega, fun x hx h0 _ => ?_⟩
    rw [val_input x g f (by omega), h0]; simp [dnf]
  | cons term T ih =>
    obtain ⟨g1, r, e1, hr, hv1⟩ := ih hg (fun s hs => hT s (by simp [hs]))
    obtain ⟨g2, a, e2, ha, hv2⟩ := chain_and e1.1 t term (by omega) (hT term (by simp))
    have hr2 : r < n + g2.length := by have := e2.2.1; omega
    obtain ⟨e3, hw, hv3⟩ := add_gate e2.1 GateOp.or (Or.inr rfl) a r ha hr2
    refine ⟨_, _, (e1.trans e2).trans e3, hw, fun x hx h0 h1 => ?_⟩
    have hterm : term.all (fun i => val x g1 i) = term.all (fun i => x.getD i false) := by
      rw [Bool.eq_iff_iff]
      simp only [List.all_eq_true]
      constructor <;> intro H i hi
      · rw [← val_input x g1 i (by have := hT term (by simp) i hi; omega)]; exact H i hi
      · rw [val_input x g1 i (by have := hT term (by simp) i hi; omega)]; exact H i hi
    rw [hv3 x hx, hv2 x hx, e2.2.2 x hx r hr, hv1 x hx h0 h1, hterm, val_input x g1 t (by omega), h1]
    simp [GateOp.eval, dnf]

lemma build_many {n} (f t : ℕ) (hf : f < n) (ht : t < n) : ∀ (k : ℕ) (T : Fin k → List (List ℕ)),
    (∀ j, ∀ term ∈ T j, ∀ i ∈ term, i < n) → ∀ g, Ok n g →
    ∃ g' : List Gate, ∃ o : Fin k → ℕ, Ext n g g' ∧ (∀ j, o j < n + g'.length) ∧
      ∀ x : List Bool, x.length = n → x.getD f false = false → x.getD t false = true → ∀ j, val x g' (o j) = dnf x (T j) := by
  intro k
  induction k with
  | zero =>
    intro T _ g hg
    exact ⟨g, fun j => j.elim0, Ext.refl hg, fun j => j.elim0, fun _ _ _ _ j => j.elim0⟩
  | succ k ih =>
    intro T hT g hg
    obtain ⟨g1, w, e1, hw, hv1⟩ := build_dnf hg f t hf ht (T 0) (hT 0)
    obtain ⟨g2, o, e2, ho, hv2⟩ := ih (fun j => T j.succ) (fun j => hT j.succ) g1 e1.1
    refine ⟨g2, Fin.cases w o, e1.trans e2, ?_, ?_⟩
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · have := e2.2.1; simp; omega
      · simpa using ho j
    · intro x hx h0 h1 j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp only [Fin.cases_zero]
        rw [e2.2.2 x hx w hw, hv1 x hx h0 h1]
      · simpa using hv2 x hx h0 h1 j

lemma circuit_mono (g : List Gate) (hg : ∀ h ∈ g, (h.op = GateOp.and ∨ h.op = GateOp.or))
    (x y : List Bool) (hl : x.length = y.length) (hxy : ∀ w, x.getD w false = true → y.getD w false = true) :
    ∀ w, val x g w = true → val y g w = true := by
  induction g using List.reverseRecOn with
  | nil => simpa [val, Circuit.wires] using hxy
  | append_singleton g h ih =>
    have ih' := ih (fun k hk => hg k (by simp [hk]))
    intro w hw
    have lx : ((⟨g, 0⟩ : Circuit).wires x).length = x.length + g.length := wires_length x g
    have ly : ((⟨g, 0⟩ : Circuit).wires y).length = x.length + g.length := by rw [wires_length, hl]
    unfold val at hw ⊢
    rw [wires_snoc] at hw ⊢
    by_cases hlt : w < x.length + g.length
    · rw [List.getD_append _ _ _ _ (by omega)] at hw ⊢
      exact ih' w hw
    · rw [List.getD_append_right _ _ _ _ (by omega)] at hw ⊢
      rw [lx] at hw
      rw [ly]
      cases hk : w - (x.length + g.length) with
      | succ k => rw [hk] at hw; simp at hw
      | zero =>
        rw [hk] at hw
        simp only [List.getD_cons_zero] at hw ⊢
        rcases hg h (by simp) with hop | hop
        · rw [hop] at hw ⊢
          simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq] at hw ⊢
          rintro b ⟨i, hi, rfl⟩
          exact ih' i (hw _ ⟨i, hi, rfl⟩)
        · rw [hop] at hw ⊢
          simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq] at hw ⊢
          obtain ⟨b, ⟨i, hi, rfl⟩, hb⟩ := hw
          exact ⟨_, ⟨i, hi, rfl⟩, ih' i hb⟩

lemma reads_of_ok' {n : ℕ} {g : List Gate} (h : Ok n g) (o : ℕ) : ReadsBack n ⟨g, o⟩ := by
  intro j hj i hi
  have e : gateAt ⟨g, o⟩ j = g[j] := by
    simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  rw [e] at hi
  exact h.2 j hj i hi

open Finset

lemma wire_of {α : Type} [DecidableEq (α → Bool)] (L : List (α → Bool)) (g : α → Bool) (hg : g ∈ L) (x : α) :
    L.idxOf g < L.length ∧ (L.map (fun h => h x)).getD (L.idxOf g) false = g x := by
  have lt := List.idxOf_lt_length_iff.2 hg
  refine ⟨lt, ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem lt]
  simp

/-- El circuito de entradas L tiene un cable que calcula f en todas las asignaciones. -/
def Has {α : Type} (L : List (α → Bool)) (g : List Gate) (f : α → Bool) : Prop :=
  ∃ w, w < L.length + g.length ∧ ∀ x : α, val (L.map (fun h => h x)) g w = f x

lemma Has.mono {α : Type} {L : List (α → Bool)} {g g' : List Gate} {f : α → Bool}
    (e : Ext L.length g g') (h : Has L g f) : Has L g' f := by
  obtain ⟨w, hw, hv⟩ := h
  refine ⟨w, by have := e.2.1; omega, fun x => ?_⟩
  rw [e.2.2 _ (List.length_map _) w hw]
  exact hv x

lemma Has.input {α : Type} [DecidableEq (α → Bool)] {L : List (α → Bool)} (g : List Gate) {f : α → Bool}
    (h : f ∈ L) : Has L g f := by
  refine ⟨L.idxOf f, by have := List.idxOf_lt_length_iff.2 h; omega, fun x => ?_⟩
  have w := wire_of L f h x
  rw [val_input _ g _ (by rw [List.length_map]; exact w.1)]
  exact w.2

lemma Has.gate {α : Type} {L : List (α → Bool)} {g : List Gate} (ok : Ok L.length g) (op : GateOp)
    (hop : op = GateOp.and ∨ op = GateOp.or) {a b f : α → Bool} (ha : Has L g a) (hb : Has L g b)
    (hf : ∀ x, op.eval [a x, b x] = f x) :
    ∃ g', Ext L.length g g' ∧ g'.length = g.length + 1 ∧ Has L g' f := by
  obtain ⟨i, hi, vi⟩ := ha
  obtain ⟨j, hj, vj⟩ := hb
  obtain ⟨e, hw, hv⟩ := add_gate ok op hop i j hi hj
  refine ⟨_, e, by simp, L.length + g.length, hw, fun x => ?_⟩
  rw [hv _ (List.length_map _), vi, vj]
  exact hf x

lemma sum_alpha (a b c d : Prop) [Decidable a] [Decidable b] [Decidable c] [Decidable d]
    (p : (¬a ∧ ¬b) ↔ (¬c ∧ ¬d)) (q : (¬¬a ∧ ¬¬b) ↔ (¬¬c ∧ ¬¬d)) :
    (if a then 1 else 0 : ℕ) + (if b then 1 else 0) = (if c then 1 else 0) + (if d then 1 else 0) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;> simp [ha, hb, hc, hd] at p q ⊢

lemma sum_beta (a b c d : Prop) [Decidable a] [Decidable b] [Decidable c] [Decidable d]
    (p : (a ∧ ¬b) ↔ (c ∧ ¬d)) (q : (¬a ∧ ¬¬b) ↔ (¬c ∧ ¬¬d)) :
    (if a then 1 else 0 : ℕ) + (if d then 1 else 0) = (if c then 1 else 0) + (if b then 1 else 0) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;> simp [ha, hb, hc, hd] at p q ⊢

lemma neg_alpha (v a b : Prop) (p : ¬v ↔ (¬a ∧ ¬b)) (q : ¬¬v ↔ (¬¬a ∧ ¬¬b)) : a ↔ b := by
  by_cases hv : v <;> by_cases ha : a <;> by_cases hb : b <;> simp [hv, ha, hb] at p q ⊢

lemma card4 {α : Type} {inst : DecidableEq α} {A B C D : Finset α} {a b c d : ℕ}
    (h1 : A.card ≤ a) (h2 : B.card ≤ b) (h3 : C.card ≤ c) (h4 : D.card ≤ d) :
    (A ∪ B ∪ (C ∪ D)).card ≤ a + b + (c + d) :=
  (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2))
    ((Finset.card_union_le _ _).trans (Nat.add_le_add h3 h4)))

lemma memU {α : Type} {i : DecidableEq α} {A B : Finset α} {x : α} (h : x ∈ A ∨ x ∈ B) : x ∈ A ∪ B :=
  Finset.mem_union.2 h

lemma memI {α β : Type} {i : DecidableEq β} {s : Finset α} {f : α → β} {a : α} (h : a ∈ s) : f a ∈ s.image f :=
  Finset.mem_image_of_mem f h

lemma memSd {α : Type} {i : DecidableEq α} {s t : Finset α} {x : α} : x ∈ s \ t ↔ x ∈ s ∧ x ∉ t := Finset.mem_sdiff

lemma memF {α : Type} {p : α → Prop} {i : DecidablePred p} {s : Finset α} {x : α} : x ∈ s.filter p ↔ x ∈ s ∧ p x :=
  Finset.mem_filter

/-- Compuertas AND que leen solo entradas. -/
lemma and_wires (x : List Bool) (ps : List (ℕ × ℕ)) (h : ∀ p ∈ ps, p.1 < x.length ∧ p.2 < x.length) :
    (⟨ps.map (fun p => ⟨GateOp.and, [p.1, p.2]⟩), 0⟩ : Circuit).wires x =
      x ++ ps.map (fun p => x.getD p.1 false && x.getD p.2 false) := by
  induction ps using List.reverseRecOn with
  | nil => simp [Circuit.wires]
  | append_singleton ps p ih =>
    have ih' := ih (fun q hq => h q (by simp [hq]))
    obtain ⟨h1, h2⟩ := h p (by simp)
    rw [List.map_append, List.map_cons, List.map_nil, wires_snoc]
    unfold val
    rw [ih', List.map_append, ← List.append_assoc]
    congr 1
    simp only [List.map_cons, List.map_nil, GateOp.eval, List.all_cons, List.all_nil, id_eq, Bool.and_true]
    rw [List.getD_append _ _ _ _ h1, List.getD_append _ _ _ _ h2]

lemma memI' {α β : Type} {i : DecidableEq β} {s : Finset α} {f : α → β} {b : β} (h : b ∈ s.image f) : ∃ a ∈ s, f a = b :=
  Finset.mem_image.1 h

lemma memI'' {α β : Type} {i : DecidableEq β} {s : Finset α} {f : α → β} {b : β} (h : b ∈ s.image f) : ∃ a ∈ s, f a = b :=
  Finset.mem_image.1 h

lemma memI'.symm' {α β : Type} {i : DecidableEq β} {s : Finset α} {f : α → β} {a : α} {b : β} (h : a ∈ s) (e : f a = b) :
    b ∈ s.image f :=
  Finset.mem_image.2 ⟨a, h, e⟩

lemma memIns {α : Type} {i : DecidableEq α} {s : Finset α} {a x : α} : x ∈ insert a s ↔ x = a ∨ x ∈ s :=
  Finset.mem_insert

lemma memU' {α : Type} {i : DecidableEq α} {A B : Finset α} {x : α} : x ∈ A ∪ B ↔ x ∈ A ∨ x ∈ B :=
  Finset.mem_union

lemma cardU {α : Type} {i : DecidableEq α} {A B : Finset α} : (A ∪ B).card ≤ A.card + B.card :=
  Finset.card_union_le A B

lemma cardDis {α : Type} {i : DecidableEq α} {A B : Finset α} (h : Disjoint A B) : (A ∪ B).card = A.card + B.card :=
  Finset.card_union_of_disjoint h

set_option maxHeartbeats 0 in
lemma sample15 : ∀ (n c : Nat) (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c),
  (∀ e ∈ E, e.1 < e.2) → Function.Surjective color →
  (∀ Z : Finset (Fin n), (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) ↔
    ∀ i j, color i = color j → (i ∈ Z ↔ j ∈ Z)) →
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let W := Finset (Fin n)
  let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : W) => !(bit i x)
  let same := fun (e : Fin n × Fin n) (x : W) => bit e.1 x == bit e.2 x
  let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit ∪
    E.image same ∪ E.image (fun e x => !(same e x))
  let need := Finset.univ.image neg ∪ E.image (fun e x => neg e.1 x && neg e.2 x) ∪
    E.image (fun e x => bit e.1 x && neg e.2 x) ∪ E.image (fun e x => neg e.1 x && bit e.2 x)
  let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
    let L := (raw ∪ S.image neg).toList
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ j, ∃ i ∈ S, color i = j) ∧ n+3*E.card-S.card ≤ p
  let comp := fun j : Fin c => Finset.univ.filter (fun i : Fin n => color i = j)
  let norm := fun x : W => x.filter (fun i => ¬ comp (color i) ⊆ x)
  let flips := fun B : Finset W => ∀ j, ∃ x ∈ B, Disjoint x (comp j) ∧ x ∪ comp j ∈ B
  let delta := fun (f : W → Bool) (j : Fin c) =>
    ((f (comp j)).toNat : Int) - ((f ∅).toNat : Int)
  let admissible := fun P : Finset W => P.image norm = P ∧
    (∀ j, ∃ z ∈ P, Disjoint z (comp j)) ∧
    ∀ f ∈ need, ∀ g : W → Bool, (g ∈ raw ∨ (g ∈ need ∧ f ≠ g)) →
      delta f = delta g → ∃ z ∈ P, f z ≠ g z
  (∀ A : Finset W, keeps A ↔ admissible (A.image norm) ∧ flips A) ∧
  (∀ (P : Finset W) (b : Nat),
    (∃ A : Finset W, A.image norm = P ∧ keeps A ∧ A.card ≤ b) ↔
      admissible P ∧ c+P.card ≤ b) ∧
  ∀ P : Finset W, admissible P → ∀ s : Fin c → W,
    (∀ j, s j ∈ P ∧ Disjoint (s j) (comp j)) →
    let B := P ∪ Finset.univ.image (fun j => s j ∪ comp j)
    B.image norm = P ∧ keeps B ∧ B.card = c+P.card := by
  intro n c E color hE hsurj hcomp
  intro W bit neg same raw need keeps comp norm flips delta admissible
  letI dec : DecidableEq (W → Bool) := fun a b => Classical.propDecidable (a = b)
  letI decW : DecidableEq W := fun a b => Classical.propDecidable (a = b)
  have bitT : ∀ i x, bit i x = true ↔ i ∈ x := fun i x => by simp [bit]
  have bitF : ∀ i x, bit i x = false ↔ i ∉ x := fun i x => by rw [← Bool.not_eq_true, bitT]
  have negT : ∀ i x, neg i x = true ↔ i ∉ x := fun i x => by simp [neg, bitF]
  have negF : ∀ i x, neg i x = false ↔ i ∈ x := fun i x => by simp [neg, bitT]
  have sameT : ∀ e x, same e x = true ↔ (e.1 ∈ x ↔ e.2 ∈ x) := by
    intro e x
    simp only [same, beq_iff_eq]
    rw [Bool.eq_iff_iff, bitT, bitT]
  have edgeColor : ∀ e ∈ E, color e.1 = color e.2 := by
    intro e he
    have := (hcomp (Finset.univ.filter (fun i => color i = color e.1))).2 (fun i j h => by simp [h]) e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, true_iff] at this
    exact this.symm
  have rawF : (fun _ => false : W → Bool) ∈ raw :=
    Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl (Finset.mem_insert_self _ _))))))
  have rawT : (fun _ => true : W → Bool) ∈ raw :=
    Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))))
  have rawB : ∀ i, bit i ∈ raw := fun i =>
    Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr
      (Finset.mem_image_of_mem _ (Finset.mem_univ _)))))))
  have rawS : ∀ e ∈ E, same e ∈ raw := fun e he =>
    Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr (Finset.mem_image.2 ⟨e, he, rfl⟩))))
  have rawD : ∀ e ∈ E, (fun x => !(same e x)) ∈ raw := fun e he =>
    Finset.mem_union.2 (Or.inr (Finset.mem_image.2 ⟨e, he, rfl⟩))
  -- atomos
  let atom : (Fin n × Fin n) × Fin 3 → (W → Bool) := fun q =>
    ![fun x => neg q.1.1 x && neg q.1.2 x, fun x => bit q.1.1 x && neg q.1.2 x, fun x => neg q.1.1 x && bit q.1.2 x] q.2
  have a0 : ∀ e x, atom (e, 0) x = true ↔ e.1 ∉ x ∧ e.2 ∉ x := fun e x => by
    show (neg e.1 x && neg e.2 x) = true ↔ _
    rw [Bool.and_eq_true, negT, negT]
  have a1 : ∀ e x, atom (e, 1) x = true ↔ e.1 ∈ x ∧ e.2 ∉ x := fun e x => by
    show (bit e.1 x && neg e.2 x) = true ↔ _
    rw [Bool.and_eq_true, bitT, negT]
  have a2 : ∀ e x, atom (e, 2) x = true ↔ e.1 ∉ x ∧ e.2 ∈ x := fun e x => by
    show (neg e.1 x && bit e.2 x) = true ↔ _
    rw [Bool.and_eq_true, negT, bitT]
  have mComp : ∀ j i, i ∈ comp j ↔ color i = j := fun j i =>
    ⟨fun h => (PEqualNP.Outside.L_meta_53217.memF.1 h).2,
      fun h => PEqualNP.Outside.L_meta_53217.memF.2 ⟨Finset.mem_univ _, h⟩⟩
  have mNorm : ∀ (x : W) i, i ∈ (norm x : Finset (Fin n)) ↔ i ∈ (x : Finset (Fin n)) ∧ ¬ (comp (color i) ⊆ (x : Finset (Fin n))) :=
    fun x i => PEqualNP.Outside.L_meta_53217.memF
  have sub_ : ∀ (x : W) j, comp j ⊆ (x : Finset (Fin n)) ↔ ∀ i, color i = j → i ∈ (x : Finset (Fin n)) := fun x j =>
    ⟨fun h i hi => h ((mComp j i).2 hi), fun h i hi => h i ((mComp j i).1 hi)⟩
  have normNorm : ∀ x : W, norm (norm x) = norm x := by
    intro x
    refine Finset.ext (fun i => ?_)
    show i ∈ (norm (norm x) : Finset (Fin n)) ↔ i ∈ (norm x : Finset (Fin n))
    rw [mNorm (norm x)]
    refine ⟨fun h => h.1, fun h => ⟨h, fun s => ?_⟩⟩
    exact ((mNorm x i).1 h).2 (fun k hk => ((mNorm x k).1 (s hk)).1)
  have normLow : ∀ (x : W) j, (∀ i, color i = j → i ∉ (x : Finset (Fin n))) → Disjoint (norm x : Finset (Fin n)) (comp j) := by
    intro x j h
    rw [Finset.disjoint_left]
    intro i hi hc
    exact h i ((mComp j i).1 hc) ((mNorm x i).1 hi).1
  let Fl : W → W → Fin c → Prop := fun x y j =>
    (∀ i, color i = j → i ∉ (x : Finset (Fin n))) ∧
    (∀ i, i ∈ (y : Finset (Fin n)) ↔ i ∈ (x : Finset (Fin n)) ∨ color i = j)
  have normFlip : ∀ x y j, Fl x y j → norm y = norm x := by
    intro x y j ⟨d, u⟩
    refine Finset.ext (fun i => ?_)
    show i ∈ (norm y : Finset (Fin n)) ↔ i ∈ (norm x : Finset (Fin n))
    rw [mNorm, mNorm, sub_, sub_, u]
    by_cases h : color i = j
    · refine iff_of_false (fun k => k.2 (fun i' hi' => (u i').2 (Or.inr (hi'.trans h)))) (fun k => d i h k.1)
    · have e : ∀ i', color i' = color i → (i' ∈ (y : Finset (Fin n)) ↔ i' ∈ (x : Finset (Fin n))) := fun i' hi' =>
        (u i').trans (or_iff_left (fun k => h (hi'.symm.trans k)))
      refine and_congr (or_iff_left h) (not_congr ?_)
      exact ⟨fun k i' hi' => (e i' hi').1 (k i' hi'), fun k i' hi' => (e i' hi').2 (k i' hi')⟩
  have flipsIff : ∀ B : Finset W, flips B ↔ ∀ j, ∃ x ∈ B, ∃ y ∈ B, Fl x y j := by
    intro B
    constructor
    · intro h j
      obtain ⟨x, hx, d, u⟩ := h j
      refine ⟨x, hx, _, u, fun i hi k => Finset.disjoint_left.1 d k ((mComp j i).2 hi), fun i => ?_⟩
      exact PEqualNP.Outside.L_meta_53217.memU'.trans (or_congr_right (mComp j i))
    · intro h j
      obtain ⟨x, hx, y, hy, d, u⟩ := h j
      refine ⟨x, hx, Finset.disjoint_left.2 (fun i k m => d i ((mComp j i).1 m) k), ?_⟩
      refine Eq.subst (motive := fun z : W => z ∈ B) ?_ hy
      refine Finset.ext (fun i => ?_)
      exact (u i).trans (PEqualNP.Outside.L_meta_53217.memU'.trans (or_congr_right (mComp j i))).symm
  -- efecto de voltear y de normalizar sobre una funcion que mira una sola componente
  let Good : (W → Bool) → Prop := fun f =>
    (∀ x y j, Fl x y j → ((f y).toNat : Int) - (f x).toNat = delta f j) ∧
    (∀ x, ((f x).toNat : Int) - (f (norm x)).toNat =
      ∑ j ∈ Finset.univ.filter (fun j => comp j ⊆ (x : Finset (Fin n))), delta f j)
  have goodConst : ∀ f : W → Bool, (∀ x y, f x = f y) → Good f := by
    intro f h
    have d0 : ∀ j, delta f j = 0 := fun j => by
      show ((f (comp j)).toNat : Int) - ((f ∅).toNat : Int) = 0
      rw [h (comp j) ∅, sub_self]
    constructor
    · intro x y j _
      rw [d0, h y x, sub_self]
    · intro x
      rw [h x (norm x), sub_self, Finset.sum_eq_zero (fun j _ => d0 j)]
  have goodLocal : ∀ (f : W → Bool) (k : Fin c),
      (∀ x y : W, (∀ i, color i = k → (i ∈ (x : Finset (Fin n)) ↔ i ∈ (y : Finset (Fin n)))) → f x = f y) → Good f := by
    intro f k loc
    have d0 : ∀ j, j ≠ k → delta f j = 0 := fun j hj => by
      show ((f (comp j)).toNat : Int) - ((f ∅).toNat : Int) = 0
      rw [loc (comp j) ∅ (fun i hi => iff_of_false (fun m => hj (((mComp j i).1 m).symm.trans hi)) (Finset.notMem_empty i)), sub_self]
    have full : ∀ x : W, (∀ i, color i = k → i ∈ (x : Finset (Fin n))) → f x = f (comp k) := fun x h =>
      loc _ _ (fun i hi => iff_of_true (h i hi) ((mComp k i).2 hi))
    have low : ∀ x : W, (∀ i, color i = k → i ∉ (x : Finset (Fin n))) → f x = f ∅ := fun x h =>
      loc _ _ (fun i hi => iff_of_false (h i hi) (Finset.notMem_empty i))
    constructor
    · intro x y j ⟨d, u⟩
      by_cases h : j = k
      · subst h
        rw [full y (fun i hi => (u i).2 (Or.inr hi)), low x d]
      · rw [d0 j h, loc y x (fun i hi => (u i).trans (or_iff_left (fun m => h (m.symm.trans hi)))), sub_self]
    · intro x
      by_cases h : comp k ⊆ (x : Finset (Fin n))
      · have a := full x ((sub_ x k).1 h)
        have b := low (norm x) (fun i hi m => ((mNorm x i).1 m).2 (by rw [hi]; exact h))
        rw [a, b, Finset.sum_eq_single_of_mem k (PEqualNP.Outside.L_meta_53217.memF.2 ⟨Finset.mem_univ _, h⟩)
          (fun j _ hj => d0 j hj)]
      · have a : f x = f (norm x) := by
          refine loc _ _ (fun i hi => ?_)
          refine Iff.symm ((mNorm x i).trans (and_iff_left ?_))
          rw [hi]; exact h
        rw [a, sub_self, Finset.sum_eq_zero]
        intro j hj
        refine d0 j (fun e => h ?_)
        rw [← e]; exact (PEqualNP.Outside.L_meta_53217.memF.1 hj).2
  have bitLoc : ∀ (i : Fin n) (x y : W), (i ∈ (x : Finset (Fin n)) ↔ i ∈ (y : Finset (Fin n))) → bit i x = bit i y := by
    intro i x y h
    rw [Bool.eq_iff_iff, bitT, bitT]; exact h
  have sameLoc : ∀ e ∈ E, ∀ (x y : W), (∀ i, color i = color e.1 → (i ∈ (x : Finset (Fin n)) ↔ i ∈ (y : Finset (Fin n)))) →
      same e x = same e y := by
    intro e he x y h
    rw [Bool.eq_iff_iff, sameT, sameT]
    exact iff_congr (h _ rfl) (h _ (edgeColor e he).symm)
  have atomLoc : ∀ e ∈ E, ∀ k, ∀ (x y : W), (∀ i, color i = color e.1 → (i ∈ (x : Finset (Fin n)) ↔ i ∈ (y : Finset (Fin n)))) →
      atom (e, k) x = atom (e, k) y := by
    intro e he k x y h
    have p := bitLoc e.1 x y (h _ rfl)
    have q := bitLoc e.2 x y (h _ (edgeColor e he).symm)
    have n1 : neg e.1 x = neg e.1 y := by show (!(bit e.1 x)) = !(bit e.1 y); rw [p]
    have n2 : neg e.2 x = neg e.2 y := by show (!(bit e.2 x)) = !(bit e.2 y); rw [q]
    fin_cases k
    · show (neg e.1 x && neg e.2 x) = (neg e.1 y && neg e.2 y); rw [n1, n2]
    · show (bit e.1 x && neg e.2 x) = (bit e.1 y && neg e.2 y); rw [p, n2]
    · show (neg e.1 x && bit e.2 x) = (neg e.1 y && bit e.2 y); rw [n1, q]
  have needCases : ∀ f ∈ need, (∃ v, f = neg v) ∨ ∃ e ∈ E, ∃ k, f = atom (e, k) := by
    intro f hfn
    simp only [need, Finset.mem_union, Finset.mem_image] at hfn
    rcases hfn with ((⟨i, -, rfl⟩ | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨e, he, 0, rfl⟩
    · exact Or.inr ⟨e, he, 1, rfl⟩
    · exact Or.inr ⟨e, he, 2, rfl⟩
  have goodNeed : ∀ f ∈ need, Good f := by
    intro f hf
    rcases needCases f hf with ⟨v, rfl⟩ | ⟨e, he, k, rfl⟩
    · refine goodLocal _ (color v) (fun x y h => ?_)
      show (!(bit v x)) = !(bit v y)
      rw [bitLoc v x y (h v rfl)]
    · exact goodLocal _ (color e.1) (atomLoc e he k)
  have goodRaw : ∀ g ∈ raw, Good g := by
    intro g hg
    rcases Finset.mem_union.1 hg with hg | hg
    · rcases Finset.mem_union.1 hg with hg | hg
      · rcases Finset.mem_union.1 hg with hg | hg
        · rcases Finset.mem_insert.1 hg with h | h
          · exact goodConst _ (fun x y => by rw [h])
          · exact goodConst _ (fun x y => by rw [Finset.mem_singleton.1 h])
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hg
          exact goodLocal _ (color i) (fun x y h => bitLoc i x y (h i rfl))
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hg
        exact goodLocal _ (color e.1) (sameLoc e he)
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hg
      refine goodLocal _ (color e.1) (fun x y h => ?_)
      show (!(same e x)) = !(same e y)
      rw [sameLoc e he x y h]
  have toNatInj : ∀ a b : Bool, (a.toNat : Int) = b.toNat → a = b := by decide
  -- las funciones pedidas son distintas sobre todas las asignaciones
  have notInj : ∀ i : Fin n, i ∉ (∅ : Finset (Fin n)) := fun i => Finset.notMem_empty i
  have negNeNeg : ∀ v w : Fin n, neg v = neg w → v = w := by
    intro v w h
    by_contra hne
    have q := congrFun h ({v} : Finset (Fin n))
    have a : neg v ({v} : Finset (Fin n)) = false := by
      rw [← Bool.not_eq_true, negT, not_not]; exact Finset.mem_singleton_self _
    have b : neg w ({v} : Finset (Fin n)) = true :=
      (negT _ _).2 (fun m => hne (Finset.mem_singleton.1 m).symm)
    rw [a, b] at q
    exact Bool.noConfusion q
  have dependsOn : ∀ e ∈ E, ∀ (k : Fin 3) (i : Fin n), (i = e.1 ∨ i = e.2) ↔
      ∃ x y : W, (∀ w, w ≠ i → (w ∈ (x : Finset (Fin n)) ↔ w ∈ (y : Finset (Fin n)))) ∧ atom (e, k) x ≠ atom (e, k) y := by
    intro e he k i
    have ne12 : e.1 ≠ e.2 := ne_of_lt (hE e he)
    constructor
    · intro hi
      have key : ∀ (x y : Finset (Fin n)), (∀ w, w ≠ i → (w ∈ x ↔ w ∈ y)) →
          ((atom (e, k) x = true ∧ ¬ atom (e, k) y = true)) →
          ∃ x y : W, (∀ w, w ≠ i → (w ∈ (x : Finset (Fin n)) ↔ w ∈ (y : Finset (Fin n)))) ∧ atom (e, k) x ≠ atom (e, k) y :=
        fun x y h t => ⟨x, y, h, fun q => t.2 (q ▸ t.1)⟩
      have one : ∀ u w : Fin n, w ≠ u → (w ∈ ({u} : Finset (Fin n)) ↔ w ∈ (∅ : Finset (Fin n))) := fun u w h =>
        iff_of_false (fun m => h (Finset.mem_singleton.1 m)) (notInj w)
      have two : ∀ u v w : Fin n, w ≠ v → (w ∈ ({u} : Finset (Fin n)) ↔ w ∈ (insert v {u} : Finset (Fin n))) := fun u v w h => by
        rw [Finset.mem_insert]; exact (or_iff_right h).symm
      have s1 : ∀ u : Fin n, u ∈ ({u} : Finset (Fin n)) := fun u => Finset.mem_singleton_self u
      have s2 : ∀ u v : Fin n, u ≠ v → u ∉ ({v} : Finset (Fin n)) := fun u v h m => h (Finset.mem_singleton.1 m)
      fin_cases k
      · refine key ∅ {i} (fun w h => (one i w h).symm) ⟨(a0 _ _).2 ⟨notInj _, notInj _⟩, fun t => ?_⟩
        have t' := (a0 _ _).1 t
        rcases hi with h | h
        · exact t'.1 (h ▸ s1 i)
        · exact t'.2 (h ▸ s1 i)
      · rcases hi with h | h
        · refine key {i} ∅ (one i) ⟨(a1 _ _).2 ⟨h ▸ s1 i, s2 _ _ (fun m => ne12 (h.symm.trans m.symm))⟩, fun t => ?_⟩
          exact notInj _ ((a1 _ _).1 t).1
        · refine key {e.1} (insert i {e.1}) (two e.1 i)
            ⟨(a1 _ _).2 ⟨s1 _, s2 _ _ ne12.symm⟩, fun t => ?_⟩
          exact ((a1 _ _).1 t).2 (h ▸ Finset.mem_insert_self _ _)
      · rcases hi with h | h
        · refine key {e.2} (insert i {e.2}) (two e.2 i)
            ⟨(a2 _ _).2 ⟨s2 _ _ ne12, s1 _⟩, fun t => ?_⟩
          exact ((a2 _ _).1 t).1 (h ▸ Finset.mem_insert_self _ _)
        · refine key {i} ∅ (one i) ⟨(a2 _ _).2 ⟨s2 _ _ (fun m => ne12 (m.trans h)), h ▸ s1 i⟩, fun t => ?_⟩
          exact notInj _ ((a2 _ _).1 t).2
    · rintro ⟨x, y, h, d⟩
      by_contra hno
      rw [not_or] at hno
      apply d
      have p := bitLoc e.1 x y (h _ (Ne.symm hno.1))
      have q := bitLoc e.2 x y (h _ (Ne.symm hno.2))
      have n1 : neg e.1 x = neg e.1 y := by show (!(bit e.1 x)) = !(bit e.1 y); rw [p]
      have n2 : neg e.2 x = neg e.2 y := by show (!(bit e.2 x)) = !(bit e.2 y); rw [q]
      fin_cases k
      · show (neg e.1 x && neg e.2 x) = (neg e.1 y && neg e.2 y); rw [n1, n2]
      · show (bit e.1 x && neg e.2 x) = (bit e.1 y && neg e.2 y); rw [p, n2]
      · show (neg e.1 x && bit e.2 x) = (neg e.1 y && bit e.2 y); rw [n1, q]
  have negNeAtom : ∀ v, ∀ e ∈ E, ∀ k, neg v ≠ atom (e, k) := by
    intro v e he k h
    have ne12 : e.1 ≠ e.2 := ne_of_lt (hE e he)
    obtain ⟨u, hu, uv⟩ : ∃ u, (u = e.1 ∨ u = e.2) ∧ u ≠ v := by
      by_cases q : e.1 = v
      · exact ⟨e.2, Or.inr rfl, fun r => ne12 (q.trans r.symm)⟩
      · exact ⟨e.1, Or.inl rfl, q⟩
    obtain ⟨x, y, s, d⟩ := (dependsOn e he k u).1 hu
    apply d
    rw [← h]
    show (!(bit v x)) = !(bit v y)
    rw [bitLoc v x y (s v (Ne.symm uv))]
  have atomInj : ∀ e ∈ E, ∀ e' ∈ E, ∀ k k' : Fin 3, atom (e, k) = atom (e', k') → (e, k) = (e', k') := by
    intro e he e' he' k k' h
    have mv : ∀ i, (i = e.1 ∨ i = e.2) ↔ (i = e'.1 ∨ i = e'.2) := fun i => by
      rw [dependsOn e he k i, dependsOn e' he' k' i, h]
    have ee : e = e' := by
      have l := hE e he
      have l' := hE e' he'
      have A1 := (mv e.1).1 (Or.inl rfl)
      have A2 := (mv e.2).1 (Or.inr rfl)
      have B1 := (mv e'.1).2 (Or.inl rfl)
      have B2 := (mv e'.2).2 (Or.inr rfl)
      rw [Fin.lt_def] at l l'
      simp only [Fin.ext_iff] at A1 A2 B1 B2
      refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> omega
    subst ee
    have ne12 : e.1 ≠ e.2 := ne_of_lt (hE e he)
    have s1 : ∀ u : Fin n, u ∈ ({u} : Finset (Fin n)) := fun u => Finset.mem_singleton_self u
    have s2 : ∀ u v : Fin n, u ≠ v → u ∉ ({v} : Finset (Fin n)) := fun u v h m => h (Finset.mem_singleton.1 m)
    have w : ∀ k : Fin 3, ∃ x : W, ∀ k' : Fin 3, atom (e, k') x = true → k' = k := by
      intro k
      fin_cases k
      · refine ⟨(∅ : Finset (Fin n)), fun k' t => ?_⟩
        fin_cases k'
        · rfl
        · exact absurd ((a1 _ _).1 t).1 (notInj _)
        · exact absurd ((a2 _ _).1 t).2 (notInj _)
      · refine ⟨({e.1} : Finset (Fin n)), fun k' t => ?_⟩
        fin_cases k'
        · exact absurd (s1 _) ((a0 _ _).1 t).1
        · rfl
        · exact absurd ((a2 _ _).1 t).2 (s2 _ _ ne12.symm)
      · refine ⟨({e.2} : Finset (Fin n)), fun k' t => ?_⟩
        fin_cases k'
        · exact absurd (s1 _) ((a0 _ _).1 t).2
        · exact absurd ((a1 _ _).1 t).1 (s2 _ _ ne12)
        · rfl
    have wt : ∀ k : Fin 3, ∀ x : W, (∀ k' : Fin 3, atom (e, k') x = true → k' = k) → ∃ z : W, atom (e, k) z = true ∧ ∀ k' : Fin 3, atom (e, k') z = true → k' = k := by
      intro k _ _
      fin_cases k
      · refine ⟨(∅ : Finset (Fin n)), (a0 _ _).2 ⟨notInj _, notInj _⟩, fun k' t => ?_⟩
        fin_cases k'
        · rfl
        · exact absurd ((a1 _ _).1 t).1 (notInj _)
        · exact absurd ((a2 _ _).1 t).2 (notInj _)
      · refine ⟨({e.1} : Finset (Fin n)), (a1 _ _).2 ⟨s1 _, s2 _ _ ne12.symm⟩, fun k' t => ?_⟩
        fin_cases k'
        · exact absurd (s1 _) ((a0 _ _).1 t).1
        · rfl
        · exact absurd ((a2 _ _).1 t).2 (s2 _ _ ne12.symm)
      · refine ⟨({e.2} : Finset (Fin n)), (a2 _ _).2 ⟨s2 _ _ ne12, s1 _⟩, fun k' t => ?_⟩
        fin_cases k'
        · exact absurd (s1 _) ((a0 _ _).1 t).2
        · exact absurd ((a1 _ _).1 t).1 (s2 _ _ ne12)
        · rfl
    obtain ⟨x, hx⟩ := w k
    obtain ⟨z, tz, uz⟩ := wt k x hx
    have : k' = k := uz k' (by rw [← h]; exact tz)
    rw [this]
  have build : ∀ (B : Finset W) (S : Finset (Fin n)) (p : ℕ),
      ((∀ j, ∃ i ∈ S, color i = j) ∧ n+3*E.card-S.card ≤ p) →
      ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 C ∧
        PEqualNP.MetaComplexity.NestedCover.ReadsBack (raw ∪ S.image neg).toList.length C ∧
        C.output < (raw ∪ S.image neg).toList.length+C.size ∧ C.size ≤ p ∧
        ∀ f ∈ need, ∃ j < (raw ∪ S.image neg).toList.length+C.size,
          ∀ x ∈ B, (C.wires ((raw ∪ S.image neg).toList.map (fun g => g x))).getD j false = f x := by
    intro B S p
    let L := (raw ∪ S.image neg).toList
    have inL : ∀ g, g ∈ raw ∨ g ∈ S.image neg → g ∈ L := fun g h => Finset.mem_toList.2 (Finset.mem_union.2 h)
    rintro ⟨meets, budget⟩
    have inRaw : ∀ g ∈ raw, g ∈ L := fun g h => inL g (Or.inl h)
    have ok0 : PEqualNP.Outside.L_meta_53217.Ok L.length [] := ⟨by simp, by simp⟩
    let Has := fun (g : List PEqualNP.CircuitLowerBounds.Gate) (f : W → Bool) => PEqualNP.Outside.L_meta_53217.Has L g f
    -- tres atomos de una arista con cuatro entradas disponibles
    have three : ∀ g, PEqualNP.Outside.L_meta_53217.Ok L.length g → ∀ e : Fin n × Fin n, ∀ a b c' d e' f' : W → Bool,
        Has g a → Has g b → Has g c' → Has g d → Has g e' → Has g f' →
        (∀ x, (a x && b x) = atom (e, 0) x) → (∀ x, (c' x && d x) = atom (e, 1) x) → (∀ x, (e' x && f' x) = atom (e, 2) x) →
        ∃ g', PEqualNP.Outside.L_meta_53217.Ext L.length g g' ∧ g'.length = g.length + 3 ∧ ∀ k, Has g' (atom (e, k)) := by
      intro g ok e a b c' d e' f' ha hb hc hd he hf q0 q1 q2
      obtain ⟨g1, x1, l1, h1⟩ := PEqualNP.Outside.L_meta_53217.Has.gate ok PEqualNP.CircuitLowerBounds.GateOp.and (Or.inl rfl) ha hb
        (f := atom (e, 0)) (fun x => by rw [← q0]; simp [PEqualNP.CircuitLowerBounds.GateOp.eval])
      obtain ⟨g2, x2, l2, h2⟩ := PEqualNP.Outside.L_meta_53217.Has.gate x1.1 PEqualNP.CircuitLowerBounds.GateOp.and (Or.inl rfl)
        (hc.mono x1) (hd.mono x1) (f := atom (e, 1)) (fun x => by rw [← q1]; simp [PEqualNP.CircuitLowerBounds.GateOp.eval])
      obtain ⟨g3, x3, l3, h3⟩ := PEqualNP.Outside.L_meta_53217.Has.gate x2.1 PEqualNP.CircuitLowerBounds.GateOp.and (Or.inl rfl)
        (he.mono (x1.trans x2)) (hf.mono (x1.trans x2)) (f := atom (e, 2)) (fun x => by rw [← q2]; simp [PEqualNP.CircuitLowerBounds.GateOp.eval])
      refine ⟨g3, (x1.trans x2).trans x3, by omega, fun k => ?_⟩
      fin_cases k
      · exact h1.mono (x2.trans x3)
      · exact h2.mono x3
      · exact h3
    have val3 : ∀ (e : Fin n × Fin n) (x : W), atom (e, 0) x = (!(bit e.1 x) && !(bit e.2 x)) ∧
        atom (e, 1) x = (bit e.1 x && !(bit e.2 x)) ∧ atom (e, 2) x = (!(bit e.1 x) && bit e.2 x) :=
      fun e x => ⟨rfl, rfl, rfl⟩
    have sameBit : ∀ (e : Fin n × Fin n) (x : W), same e x = (bit e.1 x == bit e.2 x) := by
      intro e x
      rw [Bool.eq_iff_iff, sameT, beq_iff_eq, Bool.eq_iff_iff, bitT, bitT]
    have grow : ∀ m, ∀ (T : Finset (Fin n)) (F : Finset (Fin n × Fin n)) (g : List PEqualNP.CircuitLowerBounds.Gate),
        (Tᶜ).card = m → S ⊆ T → F ⊆ E → (∀ e ∈ F, e.1 ∈ T ∧ e.2 ∈ T) → PEqualNP.Outside.L_meta_53217.Ok L.length g →
        (∀ v ∈ T, Has g (neg v)) → (∀ e ∈ F, ∀ k, Has g (atom (e, k))) → g.length + S.card = 3 * F.card + T.card →
        ∃ (F' : Finset (Fin n × Fin n)) (g' : List PEqualNP.CircuitLowerBounds.Gate), F' ⊆ E ∧
          PEqualNP.Outside.L_meta_53217.Ok L.length g' ∧ (∀ v, Has g' (neg v)) ∧ (∀ e ∈ F', ∀ k, Has g' (atom (e, k))) ∧
          g'.length + S.card = 3 * F'.card + n := by
      intro m
      induction m with
      | zero =>
        intro T F g hm _ hF _ ok hn ha len
        have full : T = Finset.univ := by
          rw [Finset.card_eq_zero, Finset.compl_eq_empty_iff] at hm
          · exact hm
        refine ⟨F, g, hF, ok, fun v => hn v (full ▸ Finset.mem_univ v), ha, ?_⟩
        rw [full, Finset.card_univ, Fintype.card_fin] at len
        exact len
      | succ m ih =>
        intro T F g hm hS hF hFT ok hn ha len
        have cross : ∃ e ∈ E, ¬ (e.1 ∈ T ↔ e.2 ∈ T) := by
          by_contra hno
          have closed : ∀ e ∈ E, e.1 ∈ T ↔ e.2 ∈ T := fun e he => by
            by_contra h
            exact hno ⟨e, he, h⟩
          have inv := (hcomp T).1 closed
          have : T = Finset.univ := by
            refine Finset.eq_univ_of_forall (fun v => ?_)
            obtain ⟨s, hs, cs⟩ := meets (color v)
            exact (inv s v cs).1 (hS hs)
          rw [this, Finset.compl_univ, Finset.card_empty] at hm
          omega
        obtain ⟨e, he, hx⟩ := cross
        have eF : e ∉ F := fun h => hx (iff_of_true (hFT e h).1 (hFT e h).2)
        have bitHas : ∀ i, Has g (bit i) := fun i => PEqualNP.Outside.L_meta_53217.Has.input g (inRaw _ (rawB i))
        have sHas : Has g (same e) := PEqualNP.Outside.L_meta_53217.Has.input g (inRaw _ (rawS e he))
        have dHas : Has g (fun x => !(same e x)) := PEqualNP.Outside.L_meta_53217.Has.input g (inRaw _ (rawD e he))
        have step : ∀ v, v ∉ T → (v = e.1 ∨ v = e.2) → (∀ w, (w = e.1 ∨ w = e.2) → w ≠ v → w ∈ T) →
            ∀ g3 : List PEqualNP.CircuitLowerBounds.Gate, PEqualNP.Outside.L_meta_53217.Ext L.length g g3 → g3.length = g.length + 3 →
            (∀ k, Has g3 (atom (e, k))) → ∀ i j : Fin 3, (∀ x, (atom (e, i) x || atom (e, j) x) = neg v x) →
            ∃ (F' : Finset (Fin n × Fin n)) (g' : List PEqualNP.CircuitLowerBounds.Gate), F' ⊆ E ∧
              PEqualNP.Outside.L_meta_53217.Ok L.length g' ∧ (∀ v, Has g' (neg v)) ∧ (∀ e ∈ F', ∀ k, Has g' (atom (e, k))) ∧
              g'.length + S.card = 3 * F'.card + n := by
          intro v vT vend other g3 x3 l3 h3 i j hor
          obtain ⟨g4, x4, l4, h4⟩ := PEqualNP.Outside.L_meta_53217.Has.gate x3.1 PEqualNP.CircuitLowerBounds.GateOp.or (Or.inr rfl)
            (h3 i) (h3 j) (f := neg v) (fun x => by rw [← hor]; simp [PEqualNP.CircuitLowerBounds.GateOp.eval])
          have inT : ∀ w, (w = e.1 ∨ w = e.2) → w ∈ insert v T := by
            intro w hw
            by_cases h : w = v
            · rw [h]; exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (other w hw h)
          have cm : ((insert v T)ᶜ).card = m := by
            rw [Finset.compl_insert, Finset.card_erase_of_mem (Finset.mem_compl.2 vT), hm]
            rfl
          refine ih (insert v T) (insert e F) g4 cm (hS.trans (Finset.subset_insert _ _)) (Finset.insert_subset he hF) ?_ x4.1 ?_ ?_ ?_
          · intro f hf
            rcases Finset.mem_insert.1 hf with rfl | hf
            · exact ⟨inT _ (Or.inl rfl), inT _ (Or.inr rfl)⟩
            · exact ⟨Finset.mem_insert_of_mem (hFT f hf).1, Finset.mem_insert_of_mem (hFT f hf).2⟩
          · intro w hw
            rcases Finset.mem_insert.1 hw with rfl | hw
            · exact h4
            · exact (hn w hw).mono (x3.trans x4)
          · intro f hf k
            rcases Finset.mem_insert.1 hf with rfl | hf
            · exact (h3 k).mono x4
            · exact (ha f hf k).mono (x3.trans x4)
          · rw [Finset.card_insert_of_notMem eF, Finset.card_insert_of_notMem vT, l4, l3]
            omega
        by_cases h1 : e.1 ∈ T
        · have h2 : e.2 ∉ T := fun h => hx (iff_of_true h1 h)
          have nu := hn _ h1
          obtain ⟨g3, x3, l3, h3⟩ := three g ok e (same e) (neg e.1) (fun x => !(same e x)) (bit e.1) (fun x => !(same e x)) (neg e.1)
            sHas nu dHas (bitHas _) dHas nu
            (fun x => by
              rw [(val3 e x).1, sameBit]; show ((bit e.1 x == bit e.2 x) && !(bit e.1 x)) = _
              cases bit e.1 x <;> cases bit e.2 x <;> rfl)
            (fun x => by
              rw [(val3 e x).2.1, sameBit]
              cases bit e.1 x <;> cases bit e.2 x <;> rfl)
            (fun x => by
              rw [(val3 e x).2.2, sameBit]; show ((!(bit e.1 x == bit e.2 x)) && !(bit e.1 x)) = _
              cases bit e.1 x <;> cases bit e.2 x <;> rfl)
          refine step e.2 h2 (Or.inr rfl) (fun w hw hne => ?_) g3 x3 l3 h3 0 1 (fun x => ?_)
          · rcases hw with rfl | rfl
            · exact h1
            · exact absurd rfl hne
          · rw [(val3 e x).1, (val3 e x).2.1]
            show _ = !(bit e.2 x)
            cases bit e.1 x <;> cases bit e.2 x <;> rfl
        · have h2 : e.2 ∈ T := by
            by_contra h
            exact hx (iff_of_false h1 h)
          have nv := hn _ h2
          obtain ⟨g3, x3, l3, h3⟩ := three g ok e (same e) (neg e.2) (fun x => !(same e x)) (neg e.2) (fun x => !(same e x)) (bit e.2)
            sHas nv dHas nv dHas (bitHas _)
            (fun x => by
              rw [(val3 e x).1, sameBit]; show ((bit e.1 x == bit e.2 x) && !(bit e.2 x)) = _
              cases bit e.1 x <;> cases bit e.2 x <;> rfl)
            (fun x => by
              rw [(val3 e x).2.1, sameBit]; show ((!(bit e.1 x == bit e.2 x)) && !(bit e.2 x)) = _
              cases bit e.1 x <;> cases bit e.2 x <;> rfl)
            (fun x => by
              rw [(val3 e x).2.2, sameBit]
              cases bit e.1 x <;> cases bit e.2 x <;> rfl)
          refine step e.1 h1 (Or.inl rfl) (fun w hw hne => ?_) g3 x3 l3 h3 0 2 (fun x => ?_)
          · rcases hw with rfl | rfl
            · exact absurd rfl hne
            · exact h2
          · rw [(val3 e x).1, (val3 e x).2.2]
            show _ = !(bit e.1 x)
            cases bit e.1 x <;> cases bit e.2 x <;> rfl
    obtain ⟨F, g, hF, ok, hn, ha, len⟩ := grow _ S ∅ [] rfl (Finset.Subset.refl _) (Finset.empty_subset _) (by simp) ok0
      (fun v hv => PEqualNP.Outside.L_meta_53217.Has.input [] (inL _ (Or.inr (Finset.mem_image_of_mem _ hv))))
      (by simp) (by simp)
    have rest : ∀ R : Finset (Fin n × Fin n), R ⊆ E → Disjoint F R →
        ∃ g', PEqualNP.Outside.L_meta_53217.Ok L.length g' ∧ (∀ v, Has g' (neg v)) ∧ (∀ e ∈ F ∪ R, ∀ k, Has g' (atom (e, k))) ∧
          g'.length + S.card = 3 * (F ∪ R).card + n := by
      intro R
      induction R using Finset.induction with
      | empty =>
        intro _ _
        exact ⟨g, ok, hn, by simpa using ha, by simpa using len⟩
      | insert e R heR ih =>
        intro hsub hdis
        obtain ⟨g1, ok1, n1, at1, l1⟩ := ih ((Finset.subset_insert _ _).trans hsub)
          (Finset.disjoint_of_subset_right (Finset.subset_insert _ _) hdis)
        have he : e ∈ E := hsub (Finset.mem_insert_self _ _)
        have eF : e ∉ F := fun h => Finset.disjoint_left.1 hdis h (Finset.mem_insert_self _ _)
        have bitHas : ∀ i, Has g1 (bit i) := fun i => PEqualNP.Outside.L_meta_53217.Has.input g1 (inRaw _ (rawB i))
        obtain ⟨g3, x3, l3, h3⟩ := three g1 ok1 e (neg e.1) (neg e.2) (bit e.1) (neg e.2) (neg e.1) (bit e.2)
          (n1 _) (n1 _) (bitHas _) (n1 _) (n1 _) (bitHas _) (fun x => rfl) (fun x => rfl) (fun x => rfl)
        refine ⟨g3, x3.1, fun v => (n1 v).mono x3, ?_, ?_⟩
        · intro f hf k
          rcases Finset.mem_union.1 hf with hf | hf
          · exact (at1 f (Finset.mem_union_left _ hf) k).mono x3
          rcases Finset.mem_insert.1 hf with rfl | hf
          · exact h3 k
          · exact (at1 f (Finset.mem_union_right _ hf) k).mono x3
        · have ne : e ∉ F ∪ R := fun h => (Finset.mem_union.1 h).elim eF heR
          rw [Finset.union_insert, Finset.card_insert_of_notMem ne, l3]
          omega
    obtain ⟨g', ok', hn', ha', len'⟩ := rest (E \ F) Finset.sdiff_subset Finset.disjoint_sdiff
    have all : F ∪ (E \ F) = E := Finset.union_sdiff_of_subset hF
    rw [all] at ha' len'
    have Lpos : 0 < L.length := lt_of_le_of_lt (Nat.zero_le _) (List.idxOf_lt_length_iff.2 (inRaw _ rawF))
    have Sn : S.card ≤ n := by simpa using Finset.card_le_univ S
    refine ⟨⟨g', 0⟩, ?_, PEqualNP.Outside.L_meta_53217.reads_of_ok' ok' 0, ?_, ?_, ?_⟩
    · intro x hx
      have := ok'.1 x hx
      exact ⟨by simpa using this.1, this.2⟩
    · show 0 < L.length + g'.length
      omega
    · show g'.length ≤ p
      omega
    · intro f hf
      have out : Has g' f := by
        rcases Finset.mem_union.1 hf with hf | hf
        · rcases Finset.mem_union.1 hf with hf | hf
          · rcases Finset.mem_union.1 hf with hf | hf
            · obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hf
              exact hn' v
            · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hf
              exact ha' e he 0
          · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hf
            exact ha' e he 1
        · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hf
          exact ha' e he 2
      obtain ⟨w, hw, hv⟩ := out
      exact ⟨w, hw, fun x _ => hv x⟩
  have equiv : ∀ A : Finset W, keeps A ↔ admissible (A.image norm) ∧ flips A := by
    intro A
    constructor
    · intro hk
      have universal : ∀ L : List (W → Bool), (fun _ => false) ∈ L → (fun _ => true) ∈ L →
          (∀ f ∈ need, ∀ x ∈ A, ∀ y ∈ A, (∀ g ∈ L, g x = true → g y = true) → f x = true → f y = true) →
          ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
            PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
            C.output < L.length+C.size ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
              ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x := by
        intro L hf ht mono
        have f0 := List.idxOf_lt_length_iff.2 hf
        have t0 := List.idxOf_lt_length_iff.2 ht
        let ord := need.equivFin
        let T : Fin need.card → List (List ℕ) := fun k =>
          (A.toList.filter (fun x => decide ((ord.symm k).1 x = true))).map
            (fun x => (List.range L.length).filter (fun i => (L.map (fun g => g x)).getD i false))
        have bnd : ∀ k, ∀ term ∈ T k, ∀ i ∈ term, i < L.length := by
          intro k term hterm i hi
          obtain ⟨x, -, rfl⟩ := List.mem_map.1 hterm
          exact List.mem_range.1 (List.mem_filter.1 hi).1
        have ok0 : PEqualNP.Outside.L_meta_53217.Ok L.length [] := ⟨by simp, by simp⟩
        obtain ⟨g, o, ext, ho, hv⟩ := PEqualNP.Outside.L_meta_53217.build_many (n := L.length) _ _ f0 t0 need.card T bnd [] ok0
        have f1 := List.idxOf_lt_length_iff.2 hf
        refine ⟨⟨g, L.idxOf (fun _ => false)⟩, ?_, PEqualNP.Outside.L_meta_53217.reads_of_ok' ext.1 _, ?_, ?_⟩
        · intro h hh
          have := ext.1.1 h hh
          exact ⟨by simpa using this.1, this.2⟩
        · show L.idxOf (fun _ => false) < L.length + g.length
          omega
        · intro f hfn
          refine ⟨o (ord ⟨f, hfn⟩), ho _, fun y hy => ?_⟩
          have len : (L.map (fun g => g y)).length = L.length := List.length_map _
          have e0 := (PEqualNP.Outside.L_meta_53217.wire_of L _ hf y).2
          have e1 := (PEqualNP.Outside.L_meta_53217.wire_of L _ ht y).2
          have key := hv _ len e0 e1 (ord ⟨f, hfn⟩)
          change PEqualNP.Outside.L_meta_53217.val (L.map (fun g => g y)) g (o (ord ⟨f, hfn⟩)) = f y
          rw [key, Bool.eq_iff_iff]
          unfold PEqualNP.Outside.L_meta_53217.dnf
          rw [List.any_eq_true]
          simp only [T, Equiv.symm_apply_apply]
          constructor
          · rintro ⟨term, hterm, hall⟩
            obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hterm
            obtain ⟨hxA, hfx⟩ := List.mem_filter.1 hx
            refine mono f hfn x (Finset.mem_toList.1 hxA) y hy (fun h hh hx1 => ?_) (of_decide_eq_true hfx)
            have wx := PEqualNP.Outside.L_meta_53217.wire_of L h hh x
            have wy := PEqualNP.Outside.L_meta_53217.wire_of L h hh y
            have := List.all_eq_true.1 hall (L.idxOf h) (List.mem_filter.2 ⟨List.mem_range.2 wx.1, by rw [wx.2]; exact hx1⟩)
            rw [wy.2] at this
            exact this
          · intro hfy
            refine ⟨_, List.mem_map.2 ⟨y, List.mem_filter.2 ⟨Finset.mem_toList.2 hy, decide_eq_true hfy⟩, rfl⟩, ?_⟩
            exact List.all_eq_true.2 (fun i hi => (List.mem_filter.1 hi).2)
      -- (1) cada componente se voltea entre dos asignaciones de la muestra
      have flip0 : ∀ j : Fin c, ∃ x ∈ A, Disjoint x (Finset.univ.filter (fun i => color i = j)) ∧
          x ∪ Finset.univ.filter (fun i => color i = j) ∈ A := by
        intro j
        by_contra hno
        set K := Finset.univ.filter (fun i => color i = j) with hK
        set S : Finset (Fin n) := Finset.univ.filter (fun i => color i ≠ j) with hS
        let L := (raw ∪ S.image neg).toList
        have mem : ∀ g, g ∈ raw ∨ g ∈ S.image neg → g ∈ L := fun g h => Finset.mem_toList.2 (Finset.mem_union.2 h)
        have hf : (fun _ => false : W → Bool) ∈ raw := rawF
        have ht : (fun _ => true : W → Bool) ∈ raw := rawT
        obtain ⟨C, c1, c2, c3, c4⟩ := universal L (mem _ (Or.inl hf)) (mem _ (Or.inl ht)) (by
          intro f hfn x hx y hy hle hfx
          have hbit : ∀ i, i ∈ x → i ∈ y := by
            intro i hi
            have m : bit i ∈ raw := rawB i
            exact (bitT i y).1 (hle _ (mem _ (Or.inl m)) ((bitT i x).2 hi))
          have hsame : ∀ e ∈ E, same e x = same e y := by
            intro e he
            have m1 : same e ∈ raw :=
              Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr (Finset.mem_image.2 ⟨e, he, rfl⟩))))
            have m2 : (fun x => !(same e x)) ∈ raw :=
              Finset.mem_union.2 (Or.inr (Finset.mem_image.2 ⟨e, he, rfl⟩))
            have a := hle _ (mem _ (Or.inl m1))
            have b := hle _ (mem _ (Or.inl m2))
            cases h1 : same e x
            · rw [h1] at b
              simp only [Bool.not_false, true_implies, Bool.not_eq_true'] at b
              exact b.symm
            · exact (a h1).symm
          have hS' : ∀ i, color i ≠ j → i ∈ y → i ∈ x := by
            intro i hi hy'
            by_contra hx'
            have m : neg i ∈ S.image neg := Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, rfl⟩
            exact (negT i y).1 (hle _ (mem _ (Or.inr m)) ((negT i x).2 hx')) hy'
          have closed : ∀ e ∈ E, e.1 ∈ y \ x ↔ e.2 ∈ y \ x := by
            intro e he
            have k : ∀ z : W, same e z = true ↔ (e.1 ∈ z ↔ e.2 ∈ z) := by
              intro z
              simp only [same, beq_iff_eq]
              rw [Bool.eq_iff_iff, bitT, bitT]
            have s' : (e.1 ∈ x ↔ e.2 ∈ x) ↔ (e.1 ∈ y ↔ e.2 ∈ y) := by
              rw [← k x, ← k y, hsame e he]
            have a := hbit e.1
            have b := hbit e.2
            have m : ∀ i, i ∈ y \ x ↔ i ∈ y ∧ i ∉ x := fun i => Finset.mem_sdiff
            rw [m, m]
            clear k hsame
            tauto
          have inv := (hcomp (y \ x)).1 closed
          have yx : y = x := by
            by_contra hne'
            have : (y \ x).Nonempty := by
              rw [Finset.sdiff_nonempty]
              intro sub
              exact hne' (Finset.Subset.antisymm sub (fun i hi => hbit i hi))
            obtain ⟨i, hi⟩ := this
            have ci : color i = j := by
              by_contra h
              obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hi
              exact h2 (hS' i h h1)
            have all : ∀ i', color i' = j → i' ∈ y \ x := fun i' h => (inv i i' (ci.trans h.symm)).1 hi
            apply hno
            refine ⟨x, hx, ?_, ?_⟩
            · rw [Finset.disjoint_right]
              intro i' h
              exact (Finset.mem_sdiff.1 (all i' (Finset.mem_filter.1 h).2)).2
            · have : x ∪ K = y := by
                ext i'
                constructor
                · intro h
                  rcases Finset.mem_union.1 h with h | h
                  · exact hbit i' h
                  · exact (Finset.mem_sdiff.1 (all i' (Finset.mem_filter.1 h).2)).1
                · intro h
                  refine Finset.mem_union.2 ?_
                  by_cases hx' : i' ∈ x
                  · exact Or.inl hx'
                  · right
                    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
                    by_contra hc'
                    exact hx' (hS' i' hc' h)
              rw [this]; exact hy
          rw [yx]; exact hfx)
        have res := (hk S C.size).1 ⟨C, c1, c2, c3, le_rfl, c4⟩
        obtain ⟨i, hi, hci⟩ := res.1 j
        exact (Finset.mem_filter.1 hi).2 hci
      have flipsA : ∀ j, ∃ x ∈ A, ∃ y ∈ A, Fl x y j := by
        intro j
        obtain ⟨x, hx, d, u⟩ := flip0 j
        refine ⟨x, hx, _, u, fun i hi k => ?_, fun i => ?_⟩
        · exact Finset.disjoint_left.1 d k (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
        · refine PEqualNP.Outside.L_meta_53217.memU'.trans (or_congr_right ?_)
          exact PEqualNP.Outside.L_meta_53217.memF.trans (and_iff_right (Finset.mem_univ i))
      let first : (Fin n × Fin n) × Fin 3 → (Fin n → W → Bool) → (W → Bool) := fun q r => ![r q.1.1, bit q.1.1, r q.1.1] q.2
      let second : (Fin n × Fin n) × Fin 3 → (Fin n → W → Bool) → (W → Bool) := fun q r => ![r q.1.2, r q.1.2, bit q.1.2] q.2
      have atomEq : ∀ q (r : Fin n → W → Bool) (x : W), (∀ i, r i x = neg i x) → atom q x = (first q r x && second q r x) := by
        rintro ⟨e, k⟩ r x h
        fin_cases k
        · show (neg e.1 x && neg e.2 x) = (r e.1 x && r e.2 x); rw [h, h]
        · show (bit e.1 x && neg e.2 x) = (bit e.1 x && r e.2 x); rw [h]
        · show (neg e.1 x && bit e.2 x) = (r e.1 x && bit e.2 x); rw [h]
      let Q := E ×ˢ (Finset.univ : Finset (Fin 3))
      have cardQ : Q.card = 3 * E.card := by simp [Q, mul_comm]
      -- circuito de una compuerta AND por atomo de R
      have small : ∀ (S : Finset (Fin n)) (r : Fin n → W → Bool) (R0 : Finset ((Fin n × Fin n) × Fin 3)) (v0 : W → Bool),
          v0 ∈ raw → (∀ i, r i ∈ raw ∨ r i ∈ S.image neg) → (∀ i, ∀ x ∈ A, r i x = neg i x) →
          ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
            PEqualNP.MetaComplexity.Monotone2 C ∧
            PEqualNP.MetaComplexity.NestedCover.ReadsBack (raw ∪ S.image neg).toList.length C ∧
            C.output < (raw ∪ S.image neg).toList.length+C.size ∧ C.size = R0.card ∧
            (∀ h, h ∈ raw ∨ h ∈ S.image neg → ∃ j < (raw ∪ S.image neg).toList.length+C.size,
              ∀ x : W, (C.wires ((raw ∪ S.image neg).toList.map (fun g => g x))).getD j false = h x) ∧
            (∀ q ∈ R0, ∃ j < (raw ∪ S.image neg).toList.length+C.size,
              ∀ x ∈ A, (C.wires ((raw ∪ S.image neg).toList.map (fun g => g x))).getD j false = atom q x) := by
        intro S r R0 v0 hv0 hr hrA
        let L := (raw ∪ S.image neg).toList
        have mem : ∀ g, g ∈ raw ∨ g ∈ S.image neg → g ∈ L := fun g h => Finset.mem_toList.2 (Finset.mem_union.2 h)
        have firstL : ∀ q', first q' r ∈ L := by
          rintro ⟨e, k⟩
          fin_cases k
          · exact mem _ (hr _)
          · exact mem _ (Or.inl (rawB _))
          · exact mem _ (hr _)
        have secondL : ∀ q', second q' r ∈ L := by
          rintro ⟨e, k⟩
          fin_cases k
          · exact mem _ (hr _)
          · exact mem _ (hr _)
          · exact mem _ (Or.inl (rawB _))
        let R := R0.toList
        let ps : List (ℕ × ℕ) := R.map (fun q' => (L.idxOf (first q' r), L.idxOf (second q' r)))
        let gates : List PEqualNP.CircuitLowerBounds.Gate := ps.map (fun p => ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [p.1, p.2]⟩)
        let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨gates, 0⟩
        have psb : ∀ p ∈ ps, p.1 < L.length ∧ p.2 < L.length := by
          intro p hp
          obtain ⟨q', -, rfl⟩ := List.mem_map.1 hp
          exact ⟨List.idxOf_lt_length_iff.2 (firstL q'), List.idxOf_lt_length_iff.2 (secondL q')⟩
        have size : C.size = R0.card := by
          show gates.length = _
          simp only [gates, ps, R, List.length_map, Finset.length_toList]
        have Lpos : 0 < L.length := lt_of_le_of_lt (Nat.zero_le _) (List.idxOf_lt_length_iff.2 (mem v0 (Or.inl hv0)))
        have wiresC : ∀ x : W, C.wires (L.map (fun g => g x)) =
            L.map (fun g => g x) ++ ps.map (fun p => (L.map (fun g => g x)).getD p.1 false && (L.map (fun g => g x)).getD p.2 false) := by
          intro x
          refine PEqualNP.Outside.L_meta_53217.and_wires _ ps (fun p hp => ?_)
          rw [List.length_map]
          exact psb p hp
        refine ⟨C, ?_, ?_, ?_, size, ?_, ?_⟩
        · intro h hh
          obtain ⟨p, -, rfl⟩ := List.mem_map.1 hh
          exact ⟨by simp, by simp⟩
        · intro j hj i hi
          have hj' : j < gates.length := hj
          have e : PEqualNP.MetaComplexity.NestedCover.gateAt C j = gates[j] := by
            simp [PEqualNP.MetaComplexity.NestedCover.gateAt, C, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
          rw [e] at hi
          have : gates[j] ∈ gates := List.getElem_mem _
          obtain ⟨p, hp, ep⟩ := List.mem_map.1 this
          rw [← ep] at hi
          simp at hi
          have := psb p hp
          change i < L.length + j
          omega
        · show 0 < L.length + C.size
          omega
        · intro h hh
          have w := List.idxOf_lt_length_iff.2 (mem h hh)
          refine ⟨L.idxOf h, lt_of_lt_of_le w (Nat.le_add_right _ _), fun x => ?_⟩
          rw [wiresC, List.getD_append _ _ _ _ (by rw [List.length_map]; exact w)]
          exact (PEqualNP.Outside.L_meta_53217.wire_of L h (mem h hh) x).2
        · intro q' hq'
          have inR : q' ∈ R := Finset.mem_toList.2 hq'
          have m := List.idxOf_lt_length_iff.2 inR
          refine ⟨L.length + R.idxOf q', ?_, fun x hx => ?_⟩
          · have : C.size = R.length := by show gates.length = _; simp [gates, ps]
            show L.length + R.idxOf q' < L.length + C.size
            omega
          · rw [wiresC, List.getD_append_right _ _ _ _ (by rw [List.length_map]; omega), List.length_map,
              Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD]
            simp only [ps, List.map_map, List.getElem?_map, List.getElem?_eq_getElem m, List.getElem_idxOf, Option.map_some,
              Option.getD_some, Function.comp]
            rw [(PEqualNP.Outside.L_meta_53217.wire_of L _ (firstL q') x).2,
              (PEqualNP.Outside.L_meta_53217.wire_of L _ (secondL q') x).2, atomEq q' r x (fun i => hrA i x hx)]
      have inQ : ∀ e ∈ E, ∀ k : Fin 3, (e, k) ∈ Q := fun e he k => Finset.mem_product.2 ⟨he, Finset.mem_univ _⟩
      -- un atomo no coincide sobre la muestra con ninguna otra funcion disponible
      have noAtom : ∀ e ∈ E, ∀ k : Fin 3, ∀ g : W → Bool,
          (g ∈ raw ∨ (∃ w, g = neg w) ∨ ∃ e' ∈ E, ∃ k' : Fin 3, (e', k') ≠ (e, k) ∧ g = atom (e', k')) →
          (∀ x ∈ A, atom (e, k) x = g x) → False := by
        intro e he k g hg eqA
        have hq := inQ e he k
        obtain ⟨C, c1, c2, c3, size, inputs, atoms⟩ := small Finset.univ neg (Q.erase (e, k)) _ rawF
          (fun i => Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ _))) (fun _ _ _ => rfl)
        have size' : C.size = 3 * E.card - 1 := by
          rw [size, Finset.card_erase_of_mem hq, cardQ]
        have res := (hk Finset.univ (3 * E.card - 1)).1 (by
          refine ⟨C, c1, c2, c3, size'.le, fun f hf => ?_⟩
          have atomCase : ∀ e' ∈ E, ∀ k' : Fin 3, ∃ j < (raw ∪ Finset.univ.image neg).toList.length + C.size,
              ∀ x ∈ A, (C.wires ((raw ∪ Finset.univ.image neg).toList.map (fun g => g x))).getD j false = atom (e', k') x := by
            intro e' he' k'
            by_cases h : (e', k') = (e, k)
            · rcases hg with hg | ⟨w, rfl⟩ | ⟨e2, he2, k2, ne2, rfl⟩
              · obtain ⟨j, hj, w⟩ := inputs g (Or.inl hg)
                exact ⟨j, hj, fun x hx => (w x).trans (h ▸ (eqA x hx).symm)⟩
              · obtain ⟨j, hj, w'⟩ := inputs (neg w) (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
                exact ⟨j, hj, fun x hx => (w' x).trans (h ▸ (eqA x hx).symm)⟩
              · obtain ⟨j, hj, w⟩ := atoms (e2, k2) (Finset.mem_erase.2 ⟨ne2, inQ e2 he2 k2⟩)
                exact ⟨j, hj, fun x hx => (w x hx).trans (h ▸ (eqA x hx).symm)⟩
            · exact atoms (e', k') (Finset.mem_erase.2 ⟨h, inQ e' he' k'⟩)
          rcases needCases f hf with ⟨v, rfl⟩ | ⟨e', he', k', rfl⟩
          · obtain ⟨j, hj, w⟩ := inputs (neg v) (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
            exact ⟨j, hj, fun x _ => w x⟩
          · exact atomCase e' he' k')
        have epos : 0 < E.card := Finset.card_pos.2 ⟨e, he⟩
        have := res.2
        rw [Finset.card_univ, Fintype.card_fin] at this
        omega
      -- una negacion no coincide sobre la muestra con una entrada u otra negacion
      have noNeg : ∀ v : Fin n, ∀ g : W → Bool, (g ∈ raw ∨ ∃ w, w ≠ v ∧ g = neg w) →
          (∀ x ∈ A, neg v x = g x) → False := by
        intro v g hg eqA
        let S : Finset (Fin n) := Finset.univ.erase v
        let r : Fin n → W → Bool := fun i => if i = v then g else neg i
        have negS : ∀ i, i ≠ v → neg i ∈ S.image neg := fun i h =>
          Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩)
        have gL : g ∈ raw ∨ g ∈ S.image neg := by
          rcases hg with hg | ⟨w, hw, rfl⟩
          · exact Or.inl hg
          · exact Or.inr (negS w hw)
        obtain ⟨C, c1, c2, c3, size, inputs, atoms⟩ := small S r Q _ rawF
          (fun i => by
            by_cases h : i = v
            · have : r i = g := if_pos h
              rw [this]; exact gL
            · have : r i = neg i := if_neg h
              rw [this]; exact Or.inr (negS i h))
          (fun i x hx => by
            by_cases h : i = v
            · have : r i = g := if_pos h
              rw [this, h]; exact (eqA x hx).symm
            · have : r i = neg i := if_neg h
              rw [this])
        have res := (hk S (3 * E.card)).1 (by
          refine ⟨C, c1, c2, c3, (size.trans cardQ).le, fun f hf => ?_⟩
          rcases needCases f hf with ⟨u, rfl⟩ | ⟨e', he', k', rfl⟩
          · by_cases h : u = v
            · obtain ⟨j, hj, w⟩ := inputs g gL
              exact ⟨j, hj, fun x hx => (w x).trans (h ▸ (eqA x hx).symm)⟩
            · obtain ⟨j, hj, w⟩ := inputs (neg u) (Or.inr (negS u h))
              exact ⟨j, hj, fun x _ => w x⟩
          · exact atoms (e', k') (inQ e' he' k'))
        have Sc : S.card = n - 1 := by
          show (Finset.univ.erase v).card = n - 1
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        have npos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) v.isLt
        have := res.2
        omega
      have cheap : ∀ f ∈ need, ∀ g : W → Bool, (g ∈ raw ∨ (g ∈ need ∧ f ≠ g)) → (∀ x ∈ A, f x = g x) → False := by
        intro f hf g hg eqA
        rcases needCases f hf with ⟨v, rfl⟩ | ⟨e, he, k, rfl⟩
        · rcases hg with hg | ⟨hg, ne'⟩
          · exact noNeg v g (Or.inl hg) eqA
          rcases needCases g hg with ⟨w, rfl⟩ | ⟨e, he, k, rfl⟩
          · exact noNeg v _ (Or.inr ⟨w, fun h => ne' (by rw [h]), rfl⟩) eqA
          · exact noAtom e he k (neg v) (Or.inr (Or.inl ⟨v, rfl⟩)) (fun x hx => (eqA x hx).symm)
        · refine noAtom e he k g ?_ eqA
          rcases hg with hg | ⟨hg, ne'⟩
          · exact Or.inl hg
          rcases needCases g hg with ⟨w, rfl⟩ | ⟨e', he', k', rfl⟩
          · exact Or.inr (Or.inl ⟨w, rfl⟩)
          · exact Or.inr (Or.inr ⟨e', he', k', fun h => ne' (by rw [h]), rfl⟩)
      refine ⟨⟨?_, ?_, ?_⟩, (flipsIff A).2 flipsA⟩
      · refine Finset.ext (fun z => ⟨fun h => ?_, fun h => ?_⟩)
        · obtain ⟨y, hy, rfl⟩ := PEqualNP.Outside.L_meta_53217.memI'' h
          obtain ⟨x, hx, rfl⟩ := PEqualNP.Outside.L_meta_53217.memI'' hy
          rw [normNorm]
          exact PEqualNP.Outside.L_meta_53217.memI'.symm' hx rfl
        · obtain ⟨x, hx, rfl⟩ := PEqualNP.Outside.L_meta_53217.memI'' h
          exact PEqualNP.Outside.L_meta_53217.memI'.symm' h (normNorm x)
      · intro j
        obtain ⟨x, hx, -, -, d, -⟩ := flipsA j
        exact ⟨norm x, PEqualNP.Outside.L_meta_53217.memI'.symm' hx rfl, normLow x j d⟩
      · intro f hf g hg hd
        by_contra hno
        refine cheap f hf g hg (fun x hx => ?_)
        have same_ : f (norm x) = g (norm x) := by
          by_contra h
          exact hno ⟨norm x, PEqualNP.Outside.L_meta_53217.memI'.symm' hx rfl, h⟩
        have Gg : Good g := by
          rcases hg with hg | hg
          · exact goodRaw g hg
          · exact goodNeed g hg.1
        have p := (goodNeed f hf).2 x
        have q := Gg.2 x
        rw [hd] at p
        have r := p.trans q.symm
        rw [same_] at r
        exact toNatInj _ _ (sub_left_inj.1 r)
    · rintro ⟨⟨-, -, adm⟩, fl⟩ S p
      intro L
      have flipsA := (flipsIff A).1 fl
      let Eq' : (W → Bool) → (W → Bool) → Prop := fun f g => ∀ x ∈ A, f x = g x
      have distinct : ∀ f ∈ need, ∀ g : W → Bool, (g ∈ raw ∨ (g ∈ need ∧ f ≠ g)) → ¬ Eq' f g := by
        intro f hf g hg heq
        have Gg : Good g := by
          rcases hg with hg | hg
          · exact goodRaw g hg
          · exact goodNeed g hg.1
        by_cases hd : delta f = delta g
        · obtain ⟨z, hz, d⟩ := adm f hf g hg hd
          obtain ⟨x, hx, rfl⟩ := PEqualNP.Outside.L_meta_53217.memI'' hz
          have p := (goodNeed f hf).2 x
          have q := Gg.2 x
          rw [hd] at p
          have r := p.trans q.symm
          rw [heq x hx] at r
          exact d (toNatInj _ _ (sub_right_inj.1 r))
        · obtain ⟨j, hj⟩ := Function.ne_iff.1 hd
          obtain ⟨x, hx, y, hy, F⟩ := flipsA j
          apply hj
          rw [← (goodNeed f hf).1 x y j F, ← Gg.1 x y j F, heq x hx, heq y hy]
      have inL : ∀ g, g ∈ raw ∨ g ∈ S.image neg → g ∈ L := fun g h => Finset.mem_toList.2 (Finset.mem_union.2 h)
      have ofL : ∀ g ∈ L, g ∈ raw ∨ ∃ s ∈ S, neg s = g := fun g hg =>
        (Finset.mem_union.1 (Finset.mem_toList.1 hg)).imp id Finset.mem_image.1
      have needNeg : ∀ v, neg v ∈ need := fun v =>
        Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl
          (Finset.mem_image_of_mem _ (Finset.mem_univ _)))))))
      have needAtom : ∀ e ∈ E, ∀ k, atom (e, k) ∈ need := by
        intro e he k
        fin_cases k
        · exact Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr (Finset.mem_image.2 ⟨e, he, rfl⟩))))))
        · exact Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr (Finset.mem_image.2 ⟨e, he, rfl⟩))))
        · exact Finset.mem_union.2 (Or.inr (Finset.mem_image.2 ⟨e, he, rfl⟩))
      have negneg : ∀ v w, Eq' (neg v) (neg w) → v = w := by
        intro v w he
        by_contra hne'
        exact distinct _ (needNeg v) _ (Or.inr ⟨needNeg w, fun h => hne' (negNeNeg v w h)⟩) he
      have negAtom : ∀ v, ∀ e ∈ E, ∀ k, ¬ Eq' (neg v) (atom (e, k)) := fun v e he k =>
        distinct _ (needNeg v) _ (Or.inr ⟨needAtom e he k, negNeAtom v e he k⟩)
      have negRaw : ∀ v, ∀ g ∈ raw, ¬ Eq' (neg v) g := fun v g hg => distinct _ (needNeg v) g (Or.inl hg)
      have atomRaw : ∀ e ∈ E, ∀ k, ∀ g, g ∈ raw ∨ (∃ i, g = neg i) → ¬ Eq' (atom (e, k)) g := by
        intro e he k g hg
        refine distinct _ (needAtom e he k) g ?_
        rcases hg with hg | ⟨i, rfl⟩
        · exact Or.inl hg
        · exact Or.inr ⟨needNeg i, (negNeAtom i e he k).symm⟩
      have atomAtom : ∀ e ∈ E, ∀ e' ∈ E, ∀ k k', Eq' (atom (e, k)) (atom (e', k')) → (e, k) = (e', k') := by
        intro e he e' he' k k' heq
        by_contra hne'
        exact distinct _ (needAtom e he k) _
          (Or.inr ⟨needAtom e' he' k', fun h => hne' (atomInj e he e' he' k k' h)⟩) heq
      constructor
      · rintro ⟨C, mono, -, -, size, comp_⟩
        have meets : ∀ j : Fin c, ∃ i ∈ S, color i = j := by
          intro j
          by_contra hno
          obtain ⟨v, hv⟩ := hsurj j
          obtain ⟨X, hX, Y, hY, d, u⟩ := flipsA j
          obtain ⟨w, -, hw⟩ := comp_ (neg v) (needNeg v)
          have r0 := hw _ hX
          have r1 := hw _ hY
          have n0 : neg v X = true := (negT _ _).2 (d v hv)
          have n1 : neg v Y = false := by
            rw [← Bool.not_eq_true, negT, not_not]; exact (u v).2 (Or.inr hv)
          rw [n0] at r0
          rw [n1] at r1
          have keepOut : ∀ i, color i ≠ j → (i ∈ (Y : Finset (Fin n)) ↔ i ∈ (X : Finset (Fin n))) := fun i h =>
            (u i).trans (or_iff_left h)
          have sameInv : ∀ e ∈ E, same e Y = same e X := by
            intro e he
            by_cases h : color e.1 = j
            · have h2 : color e.2 = j := (edgeColor e he).symm.trans h
              rw [Bool.eq_iff_iff, sameT, sameT]
              exact iff_of_true (iff_of_true ((u _).2 (Or.inr h)) ((u _).2 (Or.inr h2)))
                (iff_of_false (d _ h) (d _ h2))
            · exact sameLoc e he Y X (fun i hi => keepOut i (fun k => h (hi.symm.trans k)))
          have up : ∀ i, (L.map (fun g : W → Bool => g X)).getD i false = true →
              (L.map (fun g : W → Bool => g Y)).getD i false = true := by
            intro i hi
            by_cases hlt : i < L.length
            swap
            · rw [List.getD_eq_default _ _ (by rw [List.length_map]; omega)] at hi
              exact Bool.noConfusion hi
            rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt] at hi ⊢
            change L[i] X = true at hi
            change L[i] Y = true
            rcases ofL _ (List.getElem_mem hlt) with hg | ⟨s, hs, e⟩
            · rcases Finset.mem_union.1 hg with hg | hg
              · rcases Finset.mem_union.1 hg with hg | hg
                · rcases Finset.mem_union.1 hg with hg | hg
                  · rcases Finset.mem_insert.1 hg with e | hg
                    · rw [e] at hi; exact Bool.noConfusion hi
                    · rw [Finset.mem_singleton.1 hg]
                  · obtain ⟨i', -, e⟩ := Finset.mem_image.1 hg
                    rw [← e] at hi ⊢
                    exact (bitT _ _).2 ((u _).2 (Or.inl ((bitT _ _).1 hi)))
                · obtain ⟨f, hf, e⟩ := Finset.mem_image.1 hg
                  rw [← e] at hi ⊢
                  rw [sameInv f hf]; exact hi
              · obtain ⟨f, hf, e⟩ := Finset.mem_image.1 hg
                rw [← e] at hi ⊢
                show (!(same f Y)) = true
                rw [sameInv f hf]; exact hi
            · rw [← e] at hi ⊢
              have : color s ≠ j := fun h => hno ⟨s, hs, h⟩
              refine (negT _ _).2 (fun m => ?_)
              exact (negT _ _).1 hi ((keepOut s this).1 m)
          have gk : ∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or :=
            fun g hg => by simpa using (mono g hg).1
          have := PEqualNP.Outside.L_meta_53217.circuit_mono C.gates gk
            (L.map (fun g : W → Bool => g X)) (L.map (fun g : W → Bool => g Y))
            (by rw [List.length_map, List.length_map]) up w r0
          have h3 : (C.wires (L.map (fun g : W → Bool => g Y))).getD w false = true := this
          rw [r1] at h3
          exact Bool.noConfusion h3
        refine ⟨meets, ?_⟩
        let N : Finset (Fin n ⊕ ((Fin n × Fin n) × Fin 3)) := (Sᶜ).disjSum (E ×ˢ (Finset.univ : Finset (Fin 3)))
        let fn : Fin n ⊕ ((Fin n × Fin n) × Fin 3) → (W → Bool) := Sum.elim neg atom
        have fnNeed : ∀ q ∈ N, fn q ∈ need := by
          rintro (v | ⟨e, k⟩) hq
          · exact needNeg v
          · exact needAtom e (Finset.mem_product.1 (Finset.inr_mem_disjSum.1 hq)).1 k
        have notInput : ∀ q ∈ N, ∀ g ∈ L, ¬ Eq' (fn q) g := by
          rintro (v | ⟨e, k⟩) hq g hg heq
          · have vS : v ∉ S := Finset.mem_compl.1 (Finset.inl_mem_disjSum.1 hq)
            rcases ofL g hg with h | ⟨s, hs, rfl⟩
            · exact negRaw v g h heq
            · exact vS ((negneg v s heq) ▸ hs)
          · have he := (Finset.mem_product.1 (Finset.inr_mem_disjSum.1 hq)).1
            rcases ofL g hg with h | ⟨s, -, rfl⟩
            · exact atomRaw e he k g (Or.inl h) heq
            · exact atomRaw e he k _ (Or.inr ⟨s, rfl⟩) heq
        have distinct : ∀ q ∈ N, ∀ q' ∈ N, Eq' (fn q) (fn q') → q = q' := by
          rintro (v | ⟨e, k⟩) hq (w | ⟨e', k'⟩) hq' heq
          · rw [negneg v w heq]
          · exact absurd heq (negAtom v e' (Finset.mem_product.1 (Finset.inr_mem_disjSum.1 hq')).1 k')
          · exact absurd (fun x hx => (heq x hx).symm)
              (negAtom w e (Finset.mem_product.1 (Finset.inr_mem_disjSum.1 hq)).1 k)
          · rw [atomAtom e (Finset.mem_product.1 (Finset.inr_mem_disjSum.1 hq)).1 e'
              (Finset.mem_product.1 (Finset.inr_mem_disjSum.1 hq')).1 k k' heq]
        have wire : ∀ q : ↥N, ∃ j, j < L.length + C.size ∧ ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = fn q.1 x :=
          fun q => comp_ _ (fnNeed q.1 q.2)
        choose wj hlt hval using wire
        have high : ∀ q, L.length ≤ wj q := by
          intro q
          by_contra hc
          have hc' : wj q < L.length := not_le.1 hc
          refine notInput q.1 q.2 (L[wj q]) (List.getElem_mem hc') (fun x hx => ?_)
          rw [← hval q x hx]
          have := PEqualNP.Outside.L_meta_53217.val_input (L.map (fun g => g x)) C.gates (wj q) (by rw [List.length_map]; exact hc')
          change (C.wires (L.map (fun g => g x))).getD (wj q) false = _ at this
          rw [this, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hc']
          rfl
        let slot : ↥N → Fin C.size := fun q => ⟨wj q - L.length, by have := hlt q; have := high q; omega⟩
        have inj : Function.Injective slot := by
          intro q q' e
          have e' : wj q = wj q' := by
            have := congrArg Fin.val e
            have h1 := high q
            have h2 := high q'
            simp only [slot] at this
            omega
          exact Subtype.ext (distinct q.1 q.2 q'.1 q'.2 (fun x hx => by rw [← hval q x hx, ← hval q' x hx, e']))
        have count := Fintype.card_le_of_injective slot inj
        rw [Fintype.card_coe, Fintype.card_fin] at count
        have cardN : N.card = (n - S.card) + 3 * E.card := by
          simp only [N, Finset.card_disjSum, Finset.card_product, Finset.card_univ, Fintype.card_fin]
          rw [Finset.card_compl, Fintype.card_fin]
          ring
        have : S.card ≤ n := by simpa using Finset.card_le_univ S
        omega
      · intro h
        exact build A S p h
  have third : ∀ P : Finset W, admissible P → ∀ s : Fin c → W,
      (∀ j, s j ∈ P ∧ Disjoint (s j : Finset (Fin n)) (comp j)) →
      ∃ B : Finset W, B = P ∪ Finset.univ.image (fun j => ((s j : Finset (Fin n)) ∪ comp j : W)) ∧
        B.image norm = P ∧ keeps B ∧ B.card = c+P.card := by
    intro P adm s hs
    let up : Fin c → W := fun j => ((s j : Finset (Fin n)) ∪ comp j : W)
    refine ⟨_, rfl, ?_⟩
    have mU : ∀ j i, i ∈ (up j : Finset (Fin n)) ↔ i ∈ (s j : Finset (Fin n)) ∨ color i = j := fun j i =>
      PEqualNP.Outside.L_meta_53217.memU'.trans (or_congr_right (mComp j i))
    have F : ∀ j, Fl (s j) (up j) j := fun j =>
      ⟨fun i hi k => Finset.disjoint_left.1 (hs j).2 k ((mComp j i).2 hi), mU j⟩
    have fix : ∀ z ∈ P, norm z = z := by
      intro z hz
      have : z ∈ P.image norm := by rw [adm.1]; exact hz
      obtain ⟨x, -, rfl⟩ := PEqualNP.Outside.L_meta_53217.memI'' this
      exact normNorm x
    have notP : ∀ j, up j ∉ P := by
      intro j h
      obtain ⟨v, hv⟩ := hsurj j
      have m : v ∈ (norm (up j) : Finset (Fin n)) := by
        rw [fix _ h]; exact (mU j v).2 (Or.inr hv)
      refine ((mNorm _ v).1 m).2 ?_
      rw [hv]
      exact (sub_ _ j).2 (fun i hi => (mU j i).2 (Or.inr hi))
    have inj : Function.Injective up := by
      intro i j h
      by_contra hne'
      have nij : s i = s j := by
        have a := normFlip _ _ _ (F i)
        have b := normFlip _ _ _ (F j)
        rw [h, b, fix _ (hs i).1, fix _ (hs j).1] at a
        exact a.symm
      obtain ⟨v, hv⟩ := hsurj i
      have m : v ∈ (up j : Finset (Fin n)) := by
        rw [← h]; exact (mU i v).2 (Or.inr hv)
      rcases (mU j v).1 m with k | k
      · rw [← nij] at k
        exact (F i).1 v hv k
      · exact hne' (hv.symm.trans k)
    have img : (P ∪ Finset.univ.image up).image norm = P := by
      refine Finset.ext (fun z => ⟨fun h => ?_, fun h => ?_⟩)
      · obtain ⟨x, hx, rfl⟩ := PEqualNP.Outside.L_meta_53217.memI'' h
        rcases PEqualNP.Outside.L_meta_53217.memU'.1 hx with k | k
        · rw [fix x k]; exact k
        · obtain ⟨j, -, rfl⟩ := PEqualNP.Outside.L_meta_53217.memI'' k
          rw [normFlip _ _ _ (F j), fix _ (hs j).1]
          exact (hs j).1
      · exact PEqualNP.Outside.L_meta_53217.memI'.symm' (PEqualNP.Outside.L_meta_53217.memU'.2 (Or.inl h)) (fix z h)
    refine ⟨img, ?_, ?_⟩
    · refine (equiv _).2 ⟨?_, (flipsIff _).2 (fun j => ?_)⟩
      · exact Eq.subst (motive := admissible) img.symm adm
      · refine ⟨s j, PEqualNP.Outside.L_meta_53217.memU'.2 (Or.inl (hs j).1), up j,
          PEqualNP.Outside.L_meta_53217.memU'.2 (Or.inr (PEqualNP.Outside.L_meta_53217.memI'.symm' (Finset.mem_univ j) rfl)), F j⟩
    · have dis : Disjoint P (Finset.univ.image up) := by
        rw [Finset.disjoint_right]
        intro z hz
        obtain ⟨j, -, rfl⟩ := PEqualNP.Outside.L_meta_53217.memI'' hz
        exact notP j
      refine (PEqualNP.Outside.L_meta_53217.cardDis dis).trans ?_
      rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin, Nat.add_comm]
  refine ⟨equiv, fun P b => ?_, ?_⟩
  swap
  · intro P adm s hs B
    obtain ⟨B', e, h⟩ := third P adm s hs
    have : B' = B := by
      rw [e]
      show _ = P ∪ _
      congr!
    rw [this] at h
    exact h
  constructor
  · rintro ⟨A, rfl, hk, hb⟩
    obtain ⟨adm, fl⟩ := (equiv A).1 hk
    refine ⟨adm, le_trans ?_ hb⟩
    have ex := (flipsIff A).1 fl
    choose X hX Y hY F using ex
    let xj : Fin c → Finset (Fin n) := X
    let K : Fin c → Finset (Fin n) := fun j => Finset.univ.filter (fun i => color i = j)
    have mK : ∀ j i, i ∈ K j ↔ color i = j := fun j i => by simp [K]
    have hxj : ∀ j, xj j ∈ (A : Finset (Finset (Fin n))) := hX
    have eY : ∀ j, (Y j : Finset (Fin n)) = xj j ∪ K j := by
      intro j
      ext i
      rw [Finset.mem_union, mK]
      exact (F j).2 i
    have hflip : ∀ j, xj j ∪ K j ∈ (A : Finset (Finset (Fin n))) := fun j => eY j ▸ hY j
    have hdis : ∀ j, Disjoint (xj j) (K j) := fun j =>
      Finset.disjoint_left.2 (fun i h k => (F j).1 i ((mK j i).1 k) h)
    let Rel : Finset (Fin c) → ↥(A : Finset (Finset (Fin n))) → ↥(A : Finset (Finset (Fin n))) → Prop :=
      fun J a b => ∃ j ∈ J, a.1 = xj j ∧ b.1 = xj j ∪ K j
    let ψ : Finset (Fin c) → Finset (Fin n) → Finset (Fin n) := fun J x => x.filter (fun i => color i ∉ J)
    have psiInv : ∀ J a b, Rel J a b → ψ J a.1 = ψ J b.1 := by
      rintro J a b ⟨j, hj, h1, h2⟩
      rw [h1, h2]
      ext i
      show i ∈ (xj j).filter (fun i => color i ∉ J) ↔ i ∈ (xj j ∪ K j).filter (fun i => color i ∉ J)
      rw [Finset.mem_filter, Finset.mem_filter]
      constructor
      · rintro ⟨h, hc'⟩; exact ⟨Finset.mem_union.2 (Or.inl h), hc'⟩
      · rintro ⟨h, hc'⟩
        rcases Finset.mem_union.1 h with h | h
        · exact ⟨h, hc'⟩
        · exact absurd (((mK _ _).1 h).symm ▸ hj) hc'
    have count : ∀ J : Finset (Fin c), Nat.card (Quot (Rel J)) + J.card ≤ A.card := by
      intro J
      induction J using Finset.induction with
      | empty =>
        have : Nat.card (Quot (Rel ∅)) ≤ Nat.card ↥(A : Finset (Finset (Fin n))) :=
          Nat.card_le_card_of_surjective (Quot.mk (Rel ∅)) Quot.mk_surjective
        simpa using this
      | insert k J hkJ ih =>
        let φ : Quot (Rel J) → Quot (Rel (insert k J)) :=
          Quot.map id (fun a b ⟨j, hj, h⟩ => ⟨j, Finset.mem_insert_of_mem hj, h⟩)
        have surj : Function.Surjective φ := by
          intro q
          obtain ⟨a, rfl⟩ := Quot.mk_surjective q
          exact ⟨Quot.mk _ a, rfl⟩
        have notinj : ¬ Function.Injective φ := by
          intro inj
          let a : ↥(A : Finset (Finset (Fin n))) := ⟨xj k, hxj k⟩
          let b : ↥(A : Finset (Finset (Fin n))) := ⟨xj k ∪ K k, hflip k⟩
          have e : φ (Quot.mk _ a) = φ (Quot.mk _ b) :=
            Quot.sound ⟨k, Finset.mem_insert_self _ _, rfl, rfl⟩
          have e' := inj e
          have := congrArg (Quot.lift (fun a : ↥(A : Finset (Finset (Fin n))) => ψ J a.1) (psiInv J)) e'
          change ψ J (xj k) = ψ J (xj k ∪ K k) at this
          obtain ⟨i, hi⟩ := hsurj k
          have h2 : i ∈ ψ J (xj k ∪ K k) := by
            refine Finset.mem_filter.2 ⟨Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩), ?_⟩
            rw [hi]; exact hkJ
          rw [← this] at h2
          exact Finset.disjoint_left.1 (hdis k) (Finset.mem_filter.1 h2).1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
        have fin1 : Finite (Quot (Rel J)) := Finite.of_surjective _ Quot.mk_surjective
        have fin2 : Finite (Quot (Rel (insert k J))) := Finite.of_surjective _ Quot.mk_surjective
        have lt : Nat.card (Quot (Rel (insert k J))) < Nat.card (Quot (Rel J)) := by
          have i1 := Fintype.ofFinite (Quot (Rel J))
          have i2 := Fintype.ofFinite (Quot (Rel (insert k J)))
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
          exact Fintype.card_lt_of_surjective_not_injective φ surj notinj
        rw [Finset.card_insert_of_notMem hkJ]
        omega
    have total := count Finset.univ
    rw [Finset.card_univ, Fintype.card_fin] at total
    have normInv : ∀ a b : ↥(A : Finset (Finset (Fin n))), Rel Finset.univ a b → norm a.1 = norm b.1 := by
      rintro a b ⟨j, -, h1, h2⟩
      have e : (b.1 : W) = Y j := h2.trans (eY j).symm
      rw [e, h1]
      exact (normFlip _ _ _ (F j)).symm
    have fin1 : Finite (Quot (Rel Finset.univ)) := Finite.of_surjective _ Quot.mk_surjective
    have le : (A.image norm).card ≤ Nat.card (Quot (Rel Finset.univ)) := by
      have i1 := Fintype.ofFinite (Quot (Rel Finset.univ))
      rw [Nat.card_eq_fintype_card]
      have sub : A.image norm ⊆ Finset.univ.image
          (Quot.lift (fun a : ↥(A : Finset (Finset (Fin n))) => norm a.1) normInv) := by
        intro z hz
        obtain ⟨x, hx, rfl⟩ := PEqualNP.Outside.L_meta_53217.memI'' hz
        exact PEqualNP.Outside.L_meta_53217.memI'.symm' (a := Quot.mk _ ⟨x, hx⟩) (Finset.mem_univ _) rfl
      exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (le_of_eq Finset.card_univ))
    have cA : (A : Finset (Finset (Fin n))).card = A.card := rfl
    omega
  · rintro ⟨adm, hb⟩
    choose s hs using adm.2.1
    obtain ⟨B, -, img, hk, hc⟩ := third P adm s hs
    exact ⟨B, img, hk, hc.le.trans hb⟩

set_option maxHeartbeats 0 in
lemma sample : ∀ (n c : Nat) (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c),
  (∀ e ∈ E, e.1 < e.2) → Function.Surjective color →
  (∀ Z : Finset (Fin n), (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) ↔
    ∀ i j, color i = color j → (i ∈ Z ↔ j ∈ Z)) →
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let W := Finset (Fin n)
  let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : W) => !(bit i x)
  let same := fun (e : Fin n × Fin n) (x : W) => bit e.1 x == bit e.2 x
  let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit ∪
    E.image same ∪ E.image (fun e x => !(same e x))
  let need := Finset.univ.image neg ∪ E.image (fun e x => neg e.1 x && neg e.2 x) ∪
    E.image (fun e x => bit e.1 x && neg e.2 x) ∪ E.image (fun e x => neg e.1 x && bit e.2 x)
  let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
    let L := (raw ∪ S.image neg).toList
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ j, ∃ i ∈ S, color i = j) ∧ n+3*E.card-S.card ≤ p
  let valid := fun (D : Nat) (w : W → Nat) =>
    ∀ lost : W → Nat, (∑ x, lost x) < D →
      keeps (Finset.univ.filter (fun x => lost x < w x))
  let comp := fun j : Fin c => Finset.univ.filter (fun i : Fin n => color i = j)
  let norm := fun x : W => x.filter (fun i => ¬ comp (color i) ⊆ x)
  let delta := fun (f : W → Bool) (j : Fin c) =>
    ((f (comp j)).toNat : Int) - ((f ∅).toNat : Int)
  let canonMass := fun (w : W → Nat) (z : W) =>
    (Finset.univ.filter (fun x : W => norm x = z)).sum w
  let comparable := fun (f g : W → Bool) =>
    f ∈ need ∧ (g ∈ raw ∨ (g ∈ need ∧ f ≠ g)) ∧ delta f = delta g
  let dist := fun (M : W → Nat) (f g : W → Bool) =>
    (Finset.univ.filter (fun z : W => f z ≠ g z)).sum M
  let low := fun j : Fin c => Finset.univ.filter (fun x : W => Disjoint x (comp j))
  let overlap := fun (w : W → Nat) (j : Fin c) =>
    (low j).sum (fun x => min (w x) (w (x ∪ comp j)))
  let sorted := fun w : W → Nat => ∀ j, ∀ x ∈ low j, w (x ∪ comp j) ≤ w x
  (∀ (w : W → Nat) (D : Nat), valid D w ↔
    (∀ j, D ≤ overlap w j) ∧ ∀ f g, comparable f g → D ≤ dist (canonMass w) f g) ∧
  (∀ w : W → Nat, ∃ v : W → Nat, canonMass v = canonMass w ∧ sorted v ∧
    ∀ j, overlap w j ≤ overlap v j) ∧
  ∀ (M : W → Nat) (D : Nat), (∃ w : W → Nat, canonMass w = M ∧ valid D w) ↔
    (∀ f g, comparable f g → D ≤ dist M f g) ∧
    ∃ v : W → Nat, canonMass v = M ∧ sorted v ∧
      ∀ j, D ≤ (low j).sum (fun x => v (x ∪ comp j)) := by
  intro n c E color hE hsurj hcomp
  intro W bit neg same raw need keeps valid comp norm delta canonMass comparable dist low overlap sorted
  letI decW : DecidableEq W := fun a b => Classical.propDecidable (a = b)
  have base := (PEqualNP.Outside.L_meta_53217.sample15 n c E color hE hsurj hcomp).1
  let up : Fin c → W → W := fun j x =>
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    (x : Finset (Fin n)) ∪ comp j
  have mComp : ∀ j i, i ∈ comp j ↔ color i = j := fun j i =>
    ⟨fun h => (PEqualNP.Outside.L_meta_53217.memF.1 h).2,
      fun h => PEqualNP.Outside.L_meta_53217.memF.2 ⟨Finset.mem_univ _, h⟩⟩
  have mUp : ∀ j (x : W) i, i ∈ (up j x : Finset (Fin n)) ↔ i ∈ (x : Finset (Fin n)) ∨ color i = j := fun j x i =>
    PEqualNP.Outside.L_meta_53217.memU'.trans (or_congr_right (mComp j i))
  have mNorm : ∀ (x : W) i, i ∈ (norm x : Finset (Fin n)) ↔ i ∈ (x : Finset (Fin n)) ∧ ¬ (comp (color i) ⊆ (x : Finset (Fin n))) :=
    fun x i => PEqualNP.Outside.L_meta_53217.memF
  have ext_ : ∀ x y : W, (∀ i, i ∈ (x : Finset (Fin n)) ↔ i ∈ (y : Finset (Fin n))) → x = y := fun x y h =>
    show (x : Finset (Fin n)) = y from Finset.ext h
  let Lo : Fin c → W → Prop := fun j x => ∀ i, color i = j → i ∉ (x : Finset (Fin n))
  let Hi : Fin c → W → Prop := fun j x => ∀ i, color i = j → i ∈ (x : Finset (Fin n))
  have loDis : ∀ j (x : W), Disjoint (x : Finset (Fin n)) (comp j) ↔ Lo j x := by
    intro j x
    rw [Finset.disjoint_right]
    exact ⟨fun h i hi => h ((mComp j i).2 hi), fun h i hi => h i ((mComp j i).1 hi)⟩
  have mLow : ∀ j x, x ∈ low j ↔ Lo j x := fun j x => by
    refine PEqualNP.Outside.L_meta_53217.memF.trans ?_
    rw [loDis]
    exact and_iff_right (Finset.mem_univ _)
  have notBoth : ∀ j x, Lo j x → ¬ Hi j x := by
    intro j x h k
    obtain ⟨v, hv⟩ := hsurj j
    exact h v hv (k v hv)
  have upHi : ∀ j x, Hi j (up j x) := fun j x i hi => (mUp j x i).2 (Or.inr hi)
  have upNotLo : ∀ j x, ¬ Lo j (up j x) := fun j x h => notBoth j _ h (upHi j x)
  have upInj : ∀ j x y, Lo j x → Lo j y → up j x = up j y → x = y := by
    intro j x y hx hy h
    refine ext_ _ _ (fun i => ?_)
    by_cases k : color i = j
    · exact iff_of_false (hx i k) (hy i k)
    · have := iff_of_eq (congrArg (fun z : W => i ∈ (z : Finset (Fin n))) h)
      rw [mUp, mUp, or_iff_left k, or_iff_left k] at this
      exact this
  have normNorm : ∀ x : W, norm (norm x) = norm x := by
    intro x
    refine ext_ _ _ (fun i => ?_)
    rw [mNorm (norm x)]
    refine ⟨fun h => h.1, fun h => ⟨h, fun s => ?_⟩⟩
    exact ((mNorm x i).1 h).2 (fun k hk => ((mNorm x k).1 (s hk)).1)
  have sub_ : ∀ (x : W) j, comp j ⊆ (x : Finset (Fin n)) ↔ Hi j x := fun x j =>
    ⟨fun h i hi => h ((mComp j i).2 hi), fun h i hi => h i ((mComp j i).1 hi)⟩
  have normUp : ∀ j x, Lo j x → norm (up j x) = norm x := by
    intro j x d
    refine ext_ _ _ (fun i => ?_)
    rw [mNorm, mNorm, sub_, sub_]
    by_cases h : color i = j
    · refine iff_of_false (fun k => k.2 (fun i' hi' => (mUp j x i').2 (Or.inr (hi'.trans h)))) (fun k => d i h k.1)
    · have e : ∀ i', color i' = color i → (i' ∈ (up j x : Finset (Fin n)) ↔ i' ∈ (x : Finset (Fin n))) := fun i' hi' =>
        (mUp j x i').trans (or_iff_left (fun k => h (hi'.symm.trans k)))
      refine and_congr ((mUp j x i).trans (or_iff_left h)) (not_congr ?_)
      exact ⟨fun k i' hi' => (e i' hi').1 (k i' hi'), fun k i' hi' => (e i' hi').2 (k i' hi')⟩
  have fib : ∀ (w : W → ℕ) (Z : Finset W), Z.sum (canonMass w) = ∑ x : W, if norm x ∈ Z then w x else 0 := by
    intro w Z
    have e : ∀ z, canonMass w z = ∑ x : W, if norm x = z then w x else 0 := by
      intro z
      refine Eq.trans ?_ (Finset.sum_filter (fun x => norm x = z) w)
      exact Finset.sum_congr (by ext x; simp only [Finset.mem_filter]) (fun _ _ => rfl)
    simp only [e]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun x _ => Finset.sum_ite_eq Z (norm x) (fun _ => w x))
  have distEq : ∀ (w : W → ℕ) (f g : W → Bool),
      dist (canonMass w) f g = ∑ x : W, if f (norm x) ≠ g (norm x) then w x else 0 := by
    intro w f g
    refine (fib w _).trans (Finset.sum_congr rfl (fun x _ => ?_))
    have m : norm x ∈ (Finset.univ.filter (fun z : W => f z ≠ g z) : Finset W) ↔ f (norm x) ≠ g (norm x) :=
      Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
    by_cases h : f (norm x) ≠ g (norm x)
    · rw [if_pos h, if_pos]
      exact PEqualNP.Outside.L_meta_53217.memF.2 ⟨Finset.mem_univ _, h⟩
    · rw [if_neg h, if_neg]
      exact fun k => h (PEqualNP.Outside.L_meta_53217.memF.1 k).2
  -- primera parte
  have first : ∀ (w : W → ℕ) (D : ℕ), valid D w ↔
      (∀ j, D ≤ overlap w j) ∧ ∀ f g, comparable f g → D ≤ dist (canonMass w) f g := by
    intro w D
    let kp : (W → ℕ) → Finset W := fun lost =>
      letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
      Finset.univ.filter (fun x => lost x < w x)
    constructor
    · intro hv
      constructor
      · intro j
        by_contra lt
        let t : W → W → ℕ := fun y x =>
          (if x = y then (if w y ≤ w (up j y) then w y else 0) else 0) +
          (if x = up j y then (if w y ≤ w (up j y) then 0 else w (up j y)) else 0)
        let lost : W → ℕ := fun x => ∑ y ∈ low j, t y x
        have total : (∑ x, lost x) = overlap w j := by
          show (∑ x : W, ∑ y ∈ low j, t y x) = _
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun y _ => ?_)
          show (∑ x : W, t y x) = min (w y) (w (up j y))
          simp only [t]
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ y, Finset.sum_ite_eq' Finset.univ (up j y)]
          simp only [Finset.mem_univ, if_true]
          split_ifs <;> omega
        have hk := hv lost (by rw [total]; omega)
        obtain ⟨x, hx, d, u⟩ := ((base _).1 hk).2 j
        have xl : x ∈ low j := (mLow j x).2 ((loDis j x).1 d)
        have a := (PEqualNP.Outside.L_meta_53217.memF.1 hx).2
        have u' : up j x ∈ kp lost := by
          refine Eq.subst (motive := fun z : W => z ∈ kp lost) ?_ u
          exact ext_ _ _ (fun i => PEqualNP.Outside.L_meta_53217.memU'.trans (PEqualNP.Outside.L_meta_53217.memU'.symm))
        have b := (PEqualNP.Outside.L_meta_53217.memF.1 u').2
        have s1 : t x x ≤ lost x := Finset.single_le_sum (f := fun y => t y x) (fun _ _ => Nat.zero_le _) xl
        have s2 : t x (up j x) ≤ lost (up j x) :=
          Finset.single_le_sum (f := fun y => t y (up j x)) (fun _ _ => Nat.zero_le _) xl
        by_cases h : w x ≤ w (up j x)
        · have : w x ≤ t x x := by
            simp only [t, if_pos h, if_true]; omega
          omega
        · have : w (up j x) ≤ t x (up j x) := by
            simp only [t, if_neg h, if_true]; omega
          omega
      · intro f g cmp
        by_contra lt
        let lost : W → ℕ := fun x => if f (norm x) ≠ g (norm x) then w x else 0
        have total : (∑ x, lost x) = dist (canonMass w) f g := (distEq w f g).symm
        have hk := hv lost (by rw [total]; omega)
        obtain ⟨⟨-, -, d⟩, -⟩ := (base _).1 hk
        obtain ⟨z, hz, ne_⟩ := d f cmp.1 g cmp.2.1 cmp.2.2
        obtain ⟨x, hx, rfl⟩ := PEqualNP.Outside.L_meta_53217.memI'' hz
        have a := (PEqualNP.Outside.L_meta_53217.memF.1 hx).2
        have : lost x = w x := if_pos ne_
        omega
    · rintro ⟨ov, ds⟩ lost hl
      have fl : ∀ j, ∃ x : W, Lo j x ∧ lost x < w x ∧ lost (up j x) < w (up j x) := by
        intro j
        by_contra no
        have each : ∀ y ∈ low j, min (w y) (w (up j y)) ≤ lost y + lost (up j y) := by
          intro y hy
          by_contra k
          exact no ⟨y, (mLow j y).1 hy, by omega, by omega⟩
        have inj : Set.InjOn (up j) (low j : Set W) := fun x hx y hy h =>
          upInj j x y ((mLow j x).1 (Finset.mem_coe.1 hx)) ((mLow j y).1 (Finset.mem_coe.1 hy)) h
        have dis : Disjoint (low j) ((low j).image (up j)) := by
          rw [Finset.disjoint_right]
          intro z hz h
          obtain ⟨y, -, rfl⟩ := PEqualNP.Outside.L_meta_53217.memI'' hz
          exact upNotLo j y ((mLow j _).1 h)
        have bound : overlap w j ≤ ∑ x, lost x := by
          calc overlap w j = ∑ y ∈ low j, min (w y) (w (up j y)) := rfl
            _ ≤ ∑ y ∈ low j, (lost y + lost (up j y)) := Finset.sum_le_sum each
            _ = (∑ y ∈ low j, lost y) + ∑ z ∈ (low j).image (up j), lost z := by
              rw [Finset.sum_add_distrib, Finset.sum_image inj]
            _ = ∑ z ∈ low j ∪ (low j).image (up j), lost z := (Finset.sum_union dis).symm
            _ ≤ ∑ x, lost x := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        have := ov j
        omega
      have kept : ∀ x : W, lost x < w x → x ∈ kp lost := fun x h =>
        PEqualNP.Outside.L_meta_53217.memF.2 ⟨Finset.mem_univ _, h⟩
      show keeps (kp lost)
      refine (base _).2 ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · refine Finset.ext (fun z => ⟨fun h => ?_, fun h => ?_⟩)
        · obtain ⟨y, hy, rfl⟩ := PEqualNP.Outside.L_meta_53217.memI'' h
          obtain ⟨x, hx, rfl⟩ := PEqualNP.Outside.L_meta_53217.memI'' hy
          exact PEqualNP.Outside.L_meta_53217.memI'.symm' hx (normNorm x).symm
        · obtain ⟨x, hx, rfl⟩ := PEqualNP.Outside.L_meta_53217.memI'' h
          exact PEqualNP.Outside.L_meta_53217.memI'.symm' h (normNorm x)
      · intro j
        obtain ⟨x, lo, a, -⟩ := fl j
        refine ⟨norm x, PEqualNP.Outside.L_meta_53217.memI'.symm' (kept x a) rfl, (loDis j _).2 (fun i hi m => ?_)⟩
        exact lo i hi ((mNorm x i).1 m).1
      · intro f hf g hg hd
        by_contra no
        have each : ∀ x : W, (if f (norm x) ≠ g (norm x) then w x else 0) ≤ lost x := by
          intro x
          split_ifs with h
          · by_contra k
            exact no ⟨norm x, PEqualNP.Outside.L_meta_53217.memI'.symm' (kept x (by omega)) rfl, h⟩
          · exact Nat.zero_le _
        have a := ds f g ⟨hf, hg, hd⟩
        rw [distEq] at a
        have b := Finset.sum_le_sum (s := (Finset.univ : Finset W)) (fun x _ => each x)
        omega
      · intro j
        obtain ⟨x, lo, a, b⟩ := fl j
        refine ⟨x, kept x a, (loDis j x).2 lo, ?_⟩
        refine Eq.subst (motive := fun z : W => z ∈ kp lost) ?_ (kept _ b)
        exact ext_ _ _ (fun i => PEqualNP.Outside.L_meta_53217.memU'.trans (PEqualNP.Outside.L_meta_53217.memU'.symm))
  -- suma sobre una familia cerrada, agrupada en parejas de la componente j
  have split : ∀ (j : Fin c) (F : Finset W), (∀ y, Lo j y → (y ∈ F ↔ up j y ∈ F)) → ∀ h : W → ℕ,
      ∑ x ∈ F, h x = (∑ y ∈ F.filter (fun x => Lo j x), (h y + h (up j y))) +
        ∑ x ∈ (F.filter (fun x => ¬ Lo j x)).filter (fun x => ¬ Hi j x), h x := by
    intro j F cl h
    have highs : (F.filter (fun x => ¬ Lo j x)).filter (fun x => Hi j x) = (F.filter (fun x => Lo j x)).image (up j) := by
      ext z
      constructor
      · intro hz
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hz
        have zF := (Finset.mem_filter.1 h1).1
        let y : W := (z : Finset (Fin n)).filter (fun i => color i ≠ j)
        have my : ∀ i, i ∈ (y : Finset (Fin n)) ↔ i ∈ (z : Finset (Fin n)) ∧ color i ≠ j := fun i => Finset.mem_filter
        have ly : Lo j y := fun i hi m => ((my i).1 m).2 hi
        have e : up j y = z := by
          refine ext_ _ _ (fun i => ?_)
          rw [mUp, my]
          constructor
          · rintro (k | k)
            · exact k.1
            · exact h2 i k
          · intro k
            by_cases q : color i = j
            · exact Or.inr q
            · exact Or.inl ⟨k, q⟩
        refine PEqualNP.Outside.L_meta_53217.memI'.symm' (Finset.mem_filter.2 ⟨?_, ly⟩) e
        exact (cl y ly).2 (e.symm ▸ zF)
      · intro hz
        obtain ⟨y, hy, rfl⟩ := PEqualNP.Outside.L_meta_53217.memI'' hz
        obtain ⟨yF, ly⟩ := Finset.mem_filter.1 hy
        exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨(cl y ly).1 yF, upNotLo j y⟩, upHi j y⟩
    have inj : Set.InjOn (up j) (F.filter (fun x => Lo j x) : Set W) := fun x hx y hy e =>
      upInj j x y (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2 (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).2 e
    rw [← Finset.sum_filter_add_sum_filter_not F (fun x => Lo j x),
      ← Finset.sum_filter_add_sum_filter_not (F.filter (fun x => ¬ Lo j x)) (fun x => Hi j x),
      highs, Finset.sum_image inj, Finset.sum_add_distrib, Nat.add_assoc]
  have commUp : ∀ i j x, up i (up j x) = up j (up i x) := by
    intro i j x
    refine ext_ _ _ (fun v => ?_)
    rw [mUp, mUp, mUp, mUp]
    exact or_right_comm
  have upLo : ∀ i j x, i ≠ j → (Lo j (up i x) ↔ Lo j x) := by
    intro i j x h
    refine forall_congr' (fun v => imp_congr_right (fun hv => not_congr ?_))
    exact (mUp i x v).trans (or_iff_left (fun k => h (k.symm.trans hv)))
  have upHiO : ∀ i j x, i ≠ j → (Hi j (up i x) ↔ Hi j x) := by
    intro i j x h
    refine forall_congr' (fun v => imp_congr_right (fun hv => ?_))
    exact (mUp i x v).trans (or_iff_left (fun k => h (k.symm.trans hv)))
  -- ordenar una componente
  have one : ∀ (w : W → ℕ) (j : Fin c), ∃ v : W → ℕ, canonMass v = canonMass w ∧
      (∀ x, Lo j x → v (up j x) ≤ v x) ∧
      (∀ k, (∀ x, Lo k x → w (up k x) ≤ w x) → ∀ x, Lo k x → v (up k x) ≤ v x) ∧
      ∀ i, overlap w i ≤ overlap v i := by
    intro w j
    let dn : W → W := fun x => (x : Finset (Fin n)).filter (fun i => color i ≠ j)
    have mDn : ∀ x i, i ∈ (dn x : Finset (Fin n)) ↔ i ∈ (x : Finset (Fin n)) ∧ color i ≠ j := fun x i => Finset.mem_filter
    have dnUp : ∀ x, Lo j x → dn (up j x) = x := by
      intro x hx
      refine ext_ _ _ (fun i => ?_)
      rw [mDn, mUp]
      constructor
      · rintro ⟨k | k, q⟩
        · exact k
        · exact absurd k q
      · intro k
        exact ⟨Or.inl k, fun q => hx i q k⟩
    let v : W → ℕ := fun x =>
      if Lo j x then max (w x) (w (up j x)) else if Hi j x then min (w (dn x)) (w x) else w x
    have vLo : ∀ x, Lo j x → v x = max (w x) (w (up j x)) := fun x h => if_pos h
    have vUp : ∀ x, Lo j x → v (up j x) = min (w x) (w (up j x)) := by
      intro x h
      show (if Lo j (up j x) then _ else if Hi j (up j x) then min (w (dn (up j x))) (w (up j x)) else _) = _
      rw [if_neg (upNotLo j x), if_pos (upHi j x), dnUp x h]
    have vPart : ∀ x, ¬ Lo j x → ¬ Hi j x → v x = w x := by
      intro x a b
      show (if Lo j x then _ else if Hi j x then _ else w x) = w x
      rw [if_neg a, if_neg b]
    have part : ∀ (F : Finset W) (x : W), x ∈ (F.filter (fun x => ¬ Lo j x)).filter (fun x => ¬ Hi j x) →
        ¬ Lo j x ∧ ¬ Hi j x := fun F x hx =>
      ⟨(Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).2, (Finset.mem_filter.1 hx).2⟩
    refine ⟨v, ?_, fun x h => ?_, fun k sk x hk => ?_, fun i => ?_⟩
    · funext z
      let F : Finset W := Finset.univ.filter (fun x => norm x = z)
      have mF : ∀ x, x ∈ F ↔ norm x = z := fun x =>
        PEqualNP.Outside.L_meta_53217.memF.trans (and_iff_right (Finset.mem_univ _))
      have cl : ∀ y, Lo j y → (y ∈ F ↔ up j y ∈ F) := fun y hy => by
        rw [mF, mF, normUp j y hy]
      have eqF : ∀ u : W → ℕ, canonMass u z = ∑ x ∈ F, u x := fun u =>
        Finset.sum_congr (by ext x; simp only [F, Finset.mem_filter]) (fun _ _ => rfl)
      rw [eqF, eqF, split j F cl v, split j F cl w]
      congr 1
      · refine Finset.sum_congr rfl (fun y hy => ?_)
        have ly := (Finset.mem_filter.1 hy).2
        rw [vLo y ly, vUp y ly]
        omega
      · refine Finset.sum_congr rfl (fun x hx => ?_)
        exact vPart x (part F x hx).1 (part F x hx).2
    · rw [vUp x h, vLo x h]; omega
    · by_cases kj : k = j
      · subst kj
        rw [vUp x hk, vLo x hk]; omega
      by_cases a : Lo j x
      · have a' : Lo j (up k x) := (upLo k j x kj).2 a
        rw [vLo x a, vLo _ a']
        have p := sk x hk
        have q := sk (up j x) ((upLo j k x (Ne.symm kj)).2 hk)
        rw [commUp] at q
        omega
      by_cases b : Hi j x
      · have b' : Hi j (up k x) := (upHiO k j x kj).2 b
        have na' : ¬ Lo j (up k x) := fun h => a ((upLo k j x kj).1 h)
        have ex : up j (dn x) = x := by
          refine ext_ _ _ (fun i => ?_)
          rw [mUp, mDn]
          constructor
          · rintro (h | h)
            · exact h.1
            · exact b i h
          · intro h
            by_cases q : color i = j
            · exact Or.inr q
            · exact Or.inl ⟨h, q⟩
        have ld : Lo j (dn x) := fun i hi m => ((mDn x i).1 m).2 hi
        have kd : Lo k (dn x) := fun i hi m => hk i hi ((mDn x i).1 m).1
        have ex' : up k x = up j (up k (dn x)) := by rw [← commUp, ex]
        have ld' : Lo j (up k (dn x)) := (upLo k j _ kj).2 ld
        have e1 : v x = min (w (dn x)) (w x) := by
          have := vUp (dn x) ld
          rwa [ex] at this
        have e2 : v (up k x) = min (w (up k (dn x))) (w (up k x)) := by
          have := vUp (up k (dn x)) ld'
          rwa [← ex'] at this
        have p := sk x hk
        have q := sk (dn x) kd
        omega
      · have a' : ¬ Lo j (up k x) := fun h => a ((upLo k j x kj).1 h)
        have b' : ¬ Hi j (up k x) := fun h => b ((upHiO k j x kj).1 h)
        rw [vPart x a b, vPart _ a' b']
        exact sk x hk
    · by_cases ij : i = j
      · subst ij
        refine Finset.sum_le_sum (fun y hy => ?_)
        have ly := (mLow i y).1 hy
        show min (w y) (w (up i y)) ≤ min (v y) (v (up i y))
        rw [vLo y ly, vUp y ly]
        omega
      have cl : ∀ y, Lo j y → (y ∈ low i ↔ up j y ∈ low i) := fun y _ => by
        rw [mLow, mLow, upLo j i y (Ne.symm ij)]
      show ∑ x ∈ low i, min (w x) (w (up i x)) ≤ ∑ x ∈ low i, min (v x) (v (up i x))
      rw [split j (low i) cl (fun x => min (w x) (w (up i x))), split j (low i) cl (fun x => min (v x) (v (up i x)))]
      refine Nat.add_le_add (Finset.sum_le_sum (fun y hy => ?_)) (Finset.sum_le_sum (fun x hx => ?_))
      · have ly := (Finset.mem_filter.1 hy).2
        have ly' : Lo j (up i y) := (upLo i j y ij).2 ly
        show min (w y) (w (up i y)) + min (w (up j y)) (w (up i (up j y))) ≤
          min (v y) (v (up i y)) + min (v (up j y)) (v (up i (up j y)))
        rw [commUp i j y, vLo y ly, vLo _ ly', vUp y ly, vUp _ ly']
        omega
      · obtain ⟨a, b⟩ := part (low i) x hx
        have a' : ¬ Lo j (up i x) := fun h => a ((upLo i j x ij).1 h)
        have b' : ¬ Hi j (up i x) := fun h => b ((upHiO i j x ij).1 h)
        show min (w x) (w (up i x)) ≤ min (v x) (v (up i x))
        rw [vPart x a b, vPart _ a' b']
  have sortedEq : ∀ v : W → ℕ, sorted v ↔ ∀ j x, Lo j x → v (up j x) ≤ v x := by
    intro v
    have e : ∀ j (x : W), v (up j x) = v (up j x) := fun _ _ => rfl
    constructor
    · intro h j x hx
      have := h j x ((mLow j x).2 hx)
      have q : ∀ z : W, (∀ i, i ∈ (z : Finset (Fin n)) ↔ i ∈ (x : Finset (Fin n)) ∨ color i = j) → v z ≤ v x → v (up j x) ≤ v x := by
        intro z hz k
        have : z = up j x := ext_ _ _ (fun i => (hz i).trans (mUp j x i).symm)
        rwa [this] at k
      exact q _ (fun i => PEqualNP.Outside.L_meta_53217.memU'.trans (or_congr_right (mComp j i))) this
    · intro h j x hx
      have k := h j x ((mLow j x).1 hx)
      refine le_of_eq_of_le (congrArg v ?_) k
      exact ext_ _ _ (fun i => PEqualNP.Outside.L_meta_53217.memU'.trans (PEqualNP.Outside.L_meta_53217.memU'.symm))
  have all : ∀ w : W → ℕ, ∃ v : W → ℕ, canonMass v = canonMass w ∧ sorted v ∧ ∀ j, overlap w j ≤ overlap v j := by
    intro w
    have gen : ∀ J : Finset (Fin c), ∃ v : W → ℕ, canonMass v = canonMass w ∧
        (∀ j ∈ J, ∀ x, Lo j x → v (up j x) ≤ v x) ∧ ∀ i, overlap w i ≤ overlap v i := by
      intro J
      induction J using Finset.induction with
      | empty => exact ⟨w, rfl, fun j hj => absurd hj (Finset.notMem_empty j), fun _ => le_rfl⟩
      | insert k J _ ih =>
        obtain ⟨u, cu, su, ou⟩ := ih
        obtain ⟨v, cv, sk, keep, ov⟩ := one u k
        refine ⟨v, cv.trans cu, fun j hj => ?_, fun i => (ou i).trans (ov i)⟩
        rcases Finset.mem_insert.1 hj with h | h
        · rw [h]; exact sk
        · exact keep j (su j h)
    obtain ⟨v, cv, sv, ov⟩ := gen Finset.univ
    exact ⟨v, cv, (sortedEq v).2 (fun j => sv j (Finset.mem_univ _)), ov⟩
  have sortedOverlap : ∀ v : W → ℕ, sorted v → ∀ j, overlap v j = (low j).sum (fun x => v (up j x)) := by
    intro v h j
    refine Finset.sum_congr rfl (fun x hx => ?_)
    have k := (sortedEq v).1 h j x ((mLow j x).1 hx)
    show min (v x) (v (up j x)) = v (up j x)
    omega
  refine ⟨first, all, fun M D => ?_⟩
  constructor
  · rintro ⟨w, rfl, hv⟩
    obtain ⟨ov, ds⟩ := (first w D).1 hv
    obtain ⟨v, cv, sv, le⟩ := all w
    refine ⟨ds, v, cv, sv, fun j => ?_⟩
    have a := (ov j).trans (le j)
    rw [sortedOverlap v sv j] at a
    exact a
  · rintro ⟨ds, v, rfl, sv, hs⟩
    refine ⟨v, rfl, (first v D).2 ⟨fun j => ?_, ds⟩⟩
    rw [sortedOverlap v sv j]
    exact hs j

end PEqualNP.Outside.L_meta_53217


set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_53217 : ∀ (n c : Nat) (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c),
  (∀ e ∈ E, e.1 < e.2) → Function.Surjective color →
  (∀ Z : Finset (Fin n), (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) ↔
    ∀ i j, color i = color j → (i ∈ Z ↔ j ∈ Z)) →
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let W := Finset (Fin n)
  let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : W) => !(bit i x)
  let same := fun (e : Fin n × Fin n) (x : W) => bit e.1 x == bit e.2 x
  let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit ∪
    E.image same ∪ E.image (fun e x => !(same e x))
  let need := Finset.univ.image neg ∪ E.image (fun e x => neg e.1 x && neg e.2 x) ∪
    E.image (fun e x => bit e.1 x && neg e.2 x) ∪ E.image (fun e x => neg e.1 x && bit e.2 x)
  let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
    let L := (raw ∪ S.image neg).toList
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ j, ∃ i ∈ S, color i = j) ∧ n+3*E.card-S.card ≤ p
  let valid := fun (D : Nat) (w : W → Nat) =>
    ∀ lost : W → Nat, (∑ x, lost x) < D →
      keeps (Finset.univ.filter (fun x => lost x < w x))
  let comp := fun j : Fin c => Finset.univ.filter (fun i : Fin n => color i = j)
  let norm := fun x : W => x.filter (fun i => ¬ comp (color i) ⊆ x)
  let delta := fun (f : W → Bool) (j : Fin c) =>
    ((f (comp j)).toNat : Int) - ((f ∅).toNat : Int)
  let canonMass := fun (w : W → Nat) (z : W) =>
    (Finset.univ.filter (fun x : W => norm x = z)).sum w
  let comparable := fun (f g : W → Bool) =>
    f ∈ need ∧ (g ∈ raw ∨ (g ∈ need ∧ f ≠ g)) ∧ delta f = delta g
  let dist := fun (M : W → Nat) (f g : W → Bool) =>
    (Finset.univ.filter (fun z : W => f z ≠ g z)).sum M
  let low := fun j : Fin c => Finset.univ.filter (fun x : W => Disjoint x (comp j))
  let neutral := fun (M : W → Nat) (j : Fin c) => (low j).sum M
  ∀ (M : W → Nat), (∀ z, norm z ≠ z → M z = 0) →
    ∀ (k b D : Nat), 0 < k → 2*D = k*b →
    (2^n ≤ k ∨ ∀ j, b < neutral M j →
      ((low j).filter (fun x => 0 < M (norm x))).card ≤ k*(neutral M j-b)) →
    ((∃ w : W → Nat, (∀ z, canonMass w z = k*M z) ∧ valid D w) ↔
      (∀ j, b ≤ neutral M j) ∧
      (∀ f g, comparable f g → b ≤ 2*dist M f g) ∧
      ∀ z, norm z = z →
        2^((Finset.univ.filter (fun j : Fin c => Disjoint z (comp j) ∧ neutral M j = b)).card)
          ∣ k*M z) := by
  intro n c E color hE hsurj hcomp
  intro W bit neg same raw need keeps valid comp norm delta canonMass comparable dist low neutral M hM k b D hk hD side
  letI decW : DecidableEq W := fun a b => Classical.propDecidable (a = b)
  have first := (PEqualNP.Outside.L_meta_53217.sample n c E color hE hsurj hcomp).1
  let up : Fin c → W → W := fun j x =>
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    (x : Finset (Fin n)) ∪ comp j
  have mComp : ∀ j i, i ∈ comp j ↔ color i = j := fun j i =>
    ⟨fun h => (PEqualNP.Outside.L_meta_53217.memF.1 h).2,
      fun h => PEqualNP.Outside.L_meta_53217.memF.2 ⟨Finset.mem_univ _, h⟩⟩
  have mUp : ∀ j (x : W) i, i ∈ (up j x : Finset (Fin n)) ↔ i ∈ (x : Finset (Fin n)) ∨ color i = j := fun j x i =>
    PEqualNP.Outside.L_meta_53217.memU'.trans (or_congr_right (mComp j i))
  have mNorm : ∀ (x : W) i, i ∈ (norm x : Finset (Fin n)) ↔ i ∈ (x : Finset (Fin n)) ∧ ¬ (comp (color i) ⊆ (x : Finset (Fin n))) :=
    fun x i => PEqualNP.Outside.L_meta_53217.memF
  have ext_ : ∀ x y : W, (∀ i, i ∈ (x : Finset (Fin n)) ↔ i ∈ (y : Finset (Fin n))) → x = y := fun x y h =>
    show (x : Finset (Fin n)) = y from Finset.ext h
  let Lo : Fin c → W → Prop := fun j x => ∀ i, color i = j → i ∉ (x : Finset (Fin n))
  let Hi : Fin c → W → Prop := fun j x => ∀ i, color i = j → i ∈ (x : Finset (Fin n))
  have loDis : ∀ j (x : W), Disjoint (x : Finset (Fin n)) (comp j) ↔ Lo j x := by
    intro j x
    rw [Finset.disjoint_right]
    exact ⟨fun h i hi => h ((mComp j i).2 hi), fun h i hi => h i ((mComp j i).1 hi)⟩
  have mLow : ∀ j x, x ∈ low j ↔ Lo j x := fun j x => by
    refine PEqualNP.Outside.L_meta_53217.memF.trans ?_
    rw [loDis]
    exact and_iff_right (Finset.mem_univ _)
  have notBoth : ∀ j x, Lo j x → ¬ Hi j x := by
    intro j x h q
    obtain ⟨v, hv⟩ := hsurj j
    exact h v hv (q v hv)
  have upHi : ∀ j x, Hi j (up j x) := fun j x i hi => (mUp j x i).2 (Or.inr hi)
  have upNotLo : ∀ j x, ¬ Lo j (up j x) := fun j x h => notBoth j _ h (upHi j x)
  have upInj : ∀ j x y, Lo j x → Lo j y → up j x = up j y → x = y := by
    intro j x y hx hy h
    refine ext_ _ _ (fun i => ?_)
    by_cases q : color i = j
    · exact iff_of_false (hx i q) (hy i q)
    · have := iff_of_eq (congrArg (fun z : W => i ∈ (z : Finset (Fin n))) h)
      rw [mUp, mUp, or_iff_left q, or_iff_left q] at this
      exact this
  have sub_ : ∀ (x : W) j, comp j ⊆ (x : Finset (Fin n)) ↔ Hi j x := fun x j =>
    ⟨fun h i hi => h ((mComp j i).2 hi), fun h i hi => h i ((mComp j i).1 hi)⟩
  have normUp : ∀ j x, Lo j x → norm (up j x) = norm x := by
    intro j x d
    refine ext_ _ _ (fun i => ?_)
    rw [mNorm, mNorm, sub_, sub_]
    by_cases h : color i = j
    · refine iff_of_false (fun q => q.2 (fun i' hi' => (mUp j x i').2 (Or.inr (hi'.trans h)))) (fun q => d i h q.1)
    · have e : ∀ i', color i' = color i → (i' ∈ (up j x : Finset (Fin n)) ↔ i' ∈ (x : Finset (Fin n))) := fun i' hi' =>
        (mUp j x i').trans (or_iff_left (fun q => h (hi'.symm.trans q)))
      refine and_congr ((mUp j x i).trans (or_iff_left h)) (not_congr ?_)
      exact ⟨fun q i' hi' => (e i' hi').1 (q i' hi'), fun q i' hi' => (e i' hi').2 (q i' hi')⟩
  -- una asignacion es baja o alta en j exactamente cuando su forma normal es baja en j
  have sides : ∀ j x, Lo j (norm x) ↔ (Lo j x ∨ Hi j x) := by
    intro j x
    constructor
    · intro h
      by_cases hh : Hi j x
      · exact Or.inr hh
      refine Or.inl (fun i hi m => h i hi ((mNorm x i).2 ⟨m, fun s => hh ?_⟩))
      rw [hi] at s
      exact (sub_ x j).1 s
    · rintro (h | h) i hi m
      · exact h i hi ((mNorm x i).1 m).1
      · refine ((mNorm x i).1 m).2 ?_
        rw [hi]
        exact (sub_ x j).2 h
  have lower : ∀ j x, Hi j x → ∃ y, Lo j y ∧ up j y = x := by
    intro j x h
    let y : W := (x : Finset (Fin n)).filter (fun i => color i ≠ j)
    have my : ∀ i, i ∈ (y : Finset (Fin n)) ↔ i ∈ (x : Finset (Fin n)) ∧ color i ≠ j := fun i => Finset.mem_filter
    refine ⟨y, fun i hi m => ((my i).1 m).2 hi, ext_ _ _ (fun i => ?_)⟩
    rw [mUp, my]
    constructor
    · rintro (q | q)
      · exact q.1
      · exact h i q
    · intro q
      by_cases r : color i = j
      · exact Or.inr r
      · exact Or.inl ⟨q, r⟩
  -- agrupar por parejas una familia sin asignaciones parciales en j
  have pairs : ∀ (j : Fin c) (F G : Finset W), (∀ y, y ∈ G ↔ y ∈ F ∧ Lo j y) →
      (∀ y, Lo j y → (y ∈ F ↔ up j y ∈ F)) → (∀ x ∈ F, Lo j x ∨ Hi j x) →
      ∀ h : W → ℕ, ∑ x ∈ F, h x = ∑ y ∈ G, (h y + h (up j y)) := by
    intro j F G mG cl two h
    have inj : Set.InjOn (up j) (G : Set W) := fun x hx y hy e =>
      upInj j x y ((mG x).1 (Finset.mem_coe.1 hx)).2 ((mG y).1 (Finset.mem_coe.1 hy)).2 e
    have dis : Disjoint G (G.image (up j)) := by
      rw [Finset.disjoint_right]
      intro z hz q
      obtain ⟨y, -, rfl⟩ := PEqualNP.Outside.L_meta_53217.memI'' hz
      exact upNotLo j y ((mG _).1 q).2
    have e : F = G ∪ G.image (up j) := by
      refine Finset.ext (fun x => ⟨fun hx => ?_, fun hx => ?_⟩)
      · refine PEqualNP.Outside.L_meta_53217.memU'.2 ?_
        rcases two x hx with q | q
        · exact Or.inl ((mG x).2 ⟨hx, q⟩)
        · obtain ⟨y, ly, ey⟩ := lower j x q
          refine Or.inr (PEqualNP.Outside.L_meta_53217.memI'.symm' ((mG y).2 ⟨(cl y ly).2 ?_, ly⟩) ey)
          rw [ey]; exact hx
      · rcases PEqualNP.Outside.L_meta_53217.memU'.1 hx with q | q
        · exact ((mG x).1 q).1
        · obtain ⟨y, hy, rfl⟩ := PEqualNP.Outside.L_meta_53217.memI'' q
          exact (cl y ((mG y).1 hy).2).1 ((mG y).1 hy).1
    rw [e, Finset.sum_union dis, Finset.sum_image inj, Finset.sum_add_distrib]
  let fiber : W → Finset W := fun z => Finset.univ.filter (fun x => norm x = z)
  have mF : ∀ z x, x ∈ fiber z ↔ norm x = z := fun z x =>
    PEqualNP.Outside.L_meta_53217.memF.trans (and_iff_right (Finset.mem_univ _))
  have canon : ∀ (w : W → ℕ) z, canonMass w z = ∑ x ∈ fiber z, w x := fun w z =>
    Finset.sum_congr (by ext x; simp only [fiber, Finset.mem_filter]) (fun _ _ => rfl)
  -- (T) el total de las parejas de j es la masa neutra de j
  have total : ∀ (w : W → ℕ), (∀ z, canonMass w z = k * M z) → ∀ j,
      ∑ x ∈ low j, (w x + w (up j x)) = k * neutral M j := by
    intro w hw j
    let F : Finset W := Finset.univ.filter (fun x => norm x ∈ low j)
    have mFF : ∀ x, x ∈ F ↔ Lo j (norm x) := fun x =>
      PEqualNP.Outside.L_meta_53217.memF.trans ((and_iff_right (Finset.mem_univ _)).trans (mLow j _))
    have a := pairs j F (low j)
      (fun y => by
        rw [mLow, mFF, sides]
        exact ⟨fun h => ⟨Or.inl h, h⟩, fun h => h.2⟩)
      (fun y hy => by
        rw [mFF, mFF, normUp j y hy])
      (fun x hx => (sides j x).1 ((mFF x).1 hx)) w
    rw [← a]
    show _ = k * ∑ z ∈ low j, M z
    rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun z _ => ((hw z).symm.trans (canon w z)))]
    have fib := Finset.sum_fiberwise_eq_sum_filter (Finset.univ : Finset W) (low j) norm w
    refine Eq.trans ?_ (Eq.trans fib.symm ?_)
    · exact Finset.sum_congr (by ext x; simp only [F, Finset.mem_filter]) (fun _ _ => rfl)
    · exact Finset.sum_congr rfl (fun z _ => Finset.sum_congr (by ext x; simp only [fiber, Finset.mem_filter]) (fun _ _ => rfl))
  let T : W → Finset (Fin c) := fun z =>
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    Finset.univ.filter (fun j : Fin c => Disjoint (z : Finset (Fin n)) (comp j) ∧ neutral M j = b)
  have mT : ∀ z j, j ∈ T z ↔ Lo j z ∧ neutral M j = b := fun z j => by
    refine PEqualNP.Outside.L_meta_53217.memF.trans ?_
    rw [loDis]
    exact and_iff_right (Finset.mem_univ _)
  -- sumar sobre una fibra con simetria en las componentes de S
  let part : W → Finset (Fin c) → Finset W := fun z S => (fiber z).filter (fun x => ∀ j ∈ S, Lo j x)
  have mP : ∀ z S x, x ∈ part z S ↔ norm x = z ∧ ∀ j ∈ S, Lo j x := fun z S x =>
    PEqualNP.Outside.L_meta_53217.memF.trans (and_congr_left' (mF z x))
  have upLo : ∀ i j x, i ≠ j → (Lo j (up i x) ↔ Lo j x) := by
    intro i j x h
    refine forall_congr' (fun v => imp_congr_right (fun hv => not_congr ?_))
    exact (mUp i x v).trans (or_iff_left (fun q => h (q.symm.trans hv)))
  have halve : ∀ (w : W → ℕ) z (S : Finset (Fin c)), (∀ j ∈ S, Lo j z) →
      (∀ j ∈ S, ∀ x, norm x = z → Lo j x → w (up j x) = w x) →
      ∑ x ∈ fiber z, w x = 2 ^ S.card * ∑ x ∈ part z S, w x := by
    intro w z S
    induction S using Finset.induction with
    | empty =>
      intro _ _
      have : part z ∅ = fiber z := Finset.ext (fun x => by
        rw [mP, mF]
        exact and_iff_left (fun j hj => absurd hj (Finset.notMem_empty j)))
      rw [this, Finset.card_empty, pow_zero, one_mul]
    | insert j S hj ih =>
      intro lz sym
      have a := ih (fun i hi => lz i (Finset.mem_insert_of_mem hi))
        (fun i hi => sym i (Finset.mem_insert_of_mem hi))
      have split := pairs j (part z S) (part z (insert j S))
        (fun y => by
          rw [mP, mP]
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨⟨h1, fun i hi => h2 i (Finset.mem_insert_of_mem hi)⟩, h2 j (Finset.mem_insert_self _ _)⟩
          · rintro ⟨⟨h1, h2⟩, h3⟩
            refine ⟨h1, fun i hi => ?_⟩
            rcases Finset.mem_insert.1 hi with q | q
            · rw [q]; exact h3
            · exact h2 i q)
        (fun y hy => by
          rw [mP, mP, normUp j y hy]
          refine and_congr_right (fun _ => forall_congr' (fun i => imp_congr_right (fun hi => ?_)))
          exact (upLo j i y (fun q => hj (q ▸ hi))).symm)
        (fun x hx => by
          have h := ((mP z S x).1 hx).1
          refine (sides j x).1 ?_
          rw [h]; exact lz j (Finset.mem_insert_self _ _)) w
      have eq2 : ∑ y ∈ part z (insert j S), (w y + w (up j y)) = 2 * ∑ y ∈ part z (insert j S), w y := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun y hy => ?_)
        obtain ⟨h1, h2⟩ := (mP _ _ _).1 hy
        rw [sym j (Finset.mem_insert_self _ _) y h1 (h2 j (Finset.mem_insert_self _ _))]
        omega
      rw [a, split, eq2, Finset.card_insert_of_notMem hj, pow_succ, Nat.mul_assoc]
  have distK : ∀ (w : W → ℕ), (∀ z, canonMass w z = k * M z) → ∀ f g, dist (canonMass w) f g = k * dist M f g := by
    intro w hw f g
    show Finset.sum _ (canonMass w) = k * Finset.sum _ M
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun z _ => hw z)
  constructor
  · rintro ⟨w, hw, hv⟩
    obtain ⟨ov, ds⟩ := (first w D).1 hv
    have overlapEq : ∀ j, ∑ x ∈ low j, min (w x) (w (up j x)) = (low j).sum (fun x => min (w x) (w (up j x))) :=
      fun _ => rfl
    have ovLe : ∀ j, D ≤ ∑ x ∈ low j, min (w x) (w (up j x)) := fun j => ov j
    have twice : ∀ j, 2 * ∑ x ∈ low j, min (w x) (w (up j x)) ≤ k * neutral M j := by
      intro j
      rw [← total w hw j, Finset.mul_sum]
      exact Finset.sum_le_sum (fun x _ => by omega)
    have bN : ∀ j, b ≤ neutral M j := by
      intro j
      have a := ovLe j
      have c' := twice j
      have : k * b ≤ k * neutral M j := by omega
      exact Nat.le_of_mul_le_mul_left this hk
    refine ⟨bN, fun f g cmp => ?_, fun z hz => ?_⟩
    · have a : D ≤ k * dist M f g := (ds f g cmp).trans (le_of_eq (distK w hw f g))
      have : k * b ≤ k * (2 * dist M f g) := by
        rw [Nat.mul_left_comm]; omega
      exact Nat.le_of_mul_le_mul_left this hk
    · have sym : ∀ j ∈ T z, ∀ x, norm x = z → Lo j x → w (up j x) = w x := by
        intro j hj x _ hx
        obtain ⟨-, tight⟩ := (mT z j).1 hj
        have eqS : ∑ y ∈ low j, 2 * min (w y) (w (up j y)) = ∑ y ∈ low j, (w y + w (up j y)) := by
          refine le_antisymm (Finset.sum_le_sum (fun y _ => by omega)) ?_
          rw [total w hw j, tight, ← hD, ← Finset.mul_sum]
          have := ovLe j
          omega
        have each := (Finset.sum_eq_sum_iff_of_le (fun y _ => by omega)).1 eqS x ((mLow j x).2 hx)
        omega
      have a := halve w z (T z) (fun j hj => ((mT z j).1 hj).1) sym
      rw [← canon, hw] at a
      exact ⟨_, a⟩
  · rintro ⟨bN, ds, dvd⟩
    let P : W → Finset W := fun z => part z (T z)
    let s : W → ℕ := fun z => k * M z / 2 ^ (T z).card
    have exQ : ∀ z, ∃ Q ⊆ P z, (norm z = z → Q.card = s z % (P z).card) ∧ (M z = 0 → Q = ∅) := by
      intro z
      by_cases hz : norm z = z
      swap
      · exact ⟨∅, Finset.empty_subset _, fun h => absurd h hz, fun _ => rfl⟩
      have zP : z ∈ P z := (mP _ _ _).2 ⟨hz, fun j hj => ((mT z j).1 hj).1⟩
      have pos : 0 < (P z).card := Finset.card_pos.2 ⟨z, zP⟩
      obtain ⟨Q, sub, cq⟩ := Finset.exists_subset_card_eq (Nat.mod_lt (s z) pos).le
      refine ⟨Q, sub, fun _ => cq, fun m0 => ?_⟩
      have : s z = 0 := by simp [s, m0]
      rw [this, Nat.zero_mod] at cq
      exact Finset.card_eq_zero.1 cq
    choose Q hQ hQc hQ0 using exQ
    let h : W → W → ℕ := fun z x => s z / (P z).card + if x ∈ Q z then 1 else 0
    let strip : W → W → W := fun z x => (x : Finset (Fin n)).filter (fun i => color i ∉ T z)
    have mS : ∀ z x i, i ∈ (strip z x : Finset (Fin n)) ↔ i ∈ (x : Finset (Fin n)) ∧ color i ∉ T z :=
      fun z x i => Finset.mem_filter
    let v : W → ℕ := fun x => h (norm x) (strip (norm x) x)
    have stripUp : ∀ z j x, j ∈ T z → strip z (up j x) = strip z x := by
      intro z j x hj
      refine ext_ _ _ (fun i => ?_)
      rw [mS, mS, mUp]
      refine and_congr_left (fun q => or_iff_left (fun r => q (by rw [r]; exact hj)))
    have stripP : ∀ z x, x ∈ P z → strip z x = x := by
      intro z x hx
      refine ext_ _ _ (fun i => ?_)
      rw [mS]
      exact and_iff_left_of_imp (fun m q => ((mP _ _ _).1 hx).2 _ q i rfl m)
    have vSym : ∀ j x, Lo j x → j ∈ T (norm x) → v (up j x) = v x := by
      intro j x hx hj
      show h (norm (up j x)) (strip (norm (up j x)) (up j x)) = h (norm x) (strip (norm x) x)
      rw [normUp j x hx, stripUp _ j x hj]
    have canonV : ∀ z, canonMass v z = k * M z := by
      intro z
      rw [canon]
      by_cases hz : norm z = z
      swap
      · have e : fiber z = ∅ := by
          refine Finset.eq_empty_of_forall_notMem (fun x hx => hz ?_)
          have q := (mF z x).1 hx
          have nn : norm (norm x) = norm x := by
            refine ext_ _ _ (fun i => ?_)
            rw [mNorm (norm x)]
            refine ⟨fun r => r.1, fun r => ⟨r, fun sb => ?_⟩⟩
            exact ((mNorm x i).1 r).2 (fun t ht => ((mNorm x t).1 (sb ht)).1)
          rw [q] at nn; exact nn
        rw [e, Finset.sum_empty, hM z hz, Nat.mul_zero]
      have a := halve v z (T z) (fun j hj => ((mT z j).1 hj).1) (fun j hj x hn hx =>
        vSym j x hx (by rw [hn]; exact hj))
      have onP : ∑ x ∈ P z, v x = s z := by
        have e : ∑ x ∈ P z, v x = ∑ x ∈ P z, h z x := by
          refine Finset.sum_congr rfl (fun x hx => ?_)
          show h (norm x) (strip (norm x) x) = h z x
          rw [((mP _ _ _).1 hx).1, stripP z x hx]
        rw [e]
        show ∑ x ∈ P z, (s z / (P z).card + if x ∈ Q z then 1 else 0) = s z
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.sum_boole,
          Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 (hQ z), Nat.cast_id, hQc z hz]
        exact Nat.div_add_mod _ _
      rw [a]
      show 2 ^ (T z).card * ∑ x ∈ P z, v x = k * M z
      rw [onP]
      exact Nat.mul_div_cancel' (dvd z hz)
    refine ⟨v, canonV, (first v D).2 ⟨fun j => ?_, fun f g cmp => ?_⟩⟩
    swap
    · refine le_trans ?_ (le_of_eq (distK v canonV f g).symm)
      have a := ds f g cmp
      have : k * b ≤ k * (2 * dist M f g) := Nat.mul_le_mul_left k a
      rw [Nat.mul_left_comm] at this
      omega
    show D ≤ ∑ x ∈ low j, min (v x) (v (up j x))
    have tot := total v canonV j
    -- los dos valores de una pareja difieren a lo mas en uno
    have close : ∀ x ∈ low j, v x + v (up j x) ≤ 2 * min (v x) (v (up j x)) + (if 0 < M (norm x) then 1 else 0) := by
      intro x hx
      have lx := (mLow j x).1 hx
      have e1 : v (up j x) = h (norm x) (strip (norm x) (up j x)) := by
        show h (norm (up j x)) (strip (norm (up j x)) (up j x)) = _
        rw [normUp j x lx]
      have e0 : v x = h (norm x) (strip (norm x) x) := rfl
      by_cases m : 0 < M (norm x)
      · rw [if_pos m, e0, e1]
        simp only [h]
        split_ifs <;> omega
      · have m0 : M (norm x) = 0 := by omega
        have z : ∀ y, h (norm x) y = 0 := fun y => by
          have s0 : s (norm x) = 0 := by simp [s, m0]
          simp [h, s0, hQ0 _ m0]
        rw [e0, e1, z, z]
        simp
    by_cases tight : neutral M j = b
    · have eqv : ∀ x ∈ low j, v x + v (up j x) = 2 * min (v x) (v (up j x)) := by
        intro x hx
        have lx := (mLow j x).1 hx
        have jT : j ∈ T (norm x) := (mT _ _).2 ⟨(sides j x).2 (Or.inl lx), tight⟩
        rw [vSym j x lx jT]; omega
      rw [Finset.sum_congr rfl eqv, ← Finset.mul_sum, tight, ← hD] at tot
      omega
    · have lt : b < neutral M j := lt_of_le_of_ne (bN j) (Ne.symm tight)
      have cnt : ((low j).filter (fun x => 0 < M (norm x))).card ≤ k * (neutral M j - b) := by
        rcases side with big | small
        · have a : ((low j).filter (fun x => 0 < M (norm x))).card ≤ 2 ^ n := by
            refine (Finset.card_le_univ _).trans (le_of_eq ?_)
            show Fintype.card (Finset (Fin n)) = 2 ^ n
            rw [Fintype.card_finset, Fintype.card_fin]
          exact a.trans (big.trans (Nat.le_mul_of_pos_right k (by omega)))
        · refine le_trans (le_of_eq ?_) (small j lt)
          congr 1
          ext x
          simp only [Finset.mem_filter]
      have sumC : ∑ x ∈ low j, (if 0 < M (norm x) then 1 else 0) = ((low j).filter (fun x => 0 < M (norm x))).card := by
        rw [Finset.sum_boole, Nat.cast_id]
      have a := Finset.sum_le_sum close
      rw [tot, Finset.sum_add_distrib, ← Finset.mul_sum, sumC] at a
      have split : k * neutral M j = k * b + k * (neutral M j - b) := by
        rw [← Nat.mul_add]; congr 1; omega
      omega
