import Target
import Mathlib

namespace ThreeSpaced

private def addBlocks : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: addBlocks xs ys

private theorem eval_addBlocks (radix : ℕ) (xs ys : List ℕ) :
    Nat.ofDigits radix (addBlocks xs ys) =
      Nat.ofDigits radix xs + Nat.ofDigits radix ys := by
  induction xs generalizing ys with
  | nil => simp [addBlocks, Nat.ofDigits]
  | cons x xs ih =>
    cases ys with
    | nil => simp [addBlocks, Nat.ofDigits]
    | cons y ys => simp only [addBlocks, Nat.ofDigits_cons, ih]; ring

private theorem eval_scale (radix a : ℕ) (xs : List ℕ) :
    Nat.ofDigits radix (xs.map (a * ·)) = a * Nat.ofDigits radix xs := by
  induction xs with
  | nil => simp [Nat.ofDigits]
  | cons x xs ih => simp only [List.map_cons, Nat.ofDigits_cons, ih]; ring

private def blocks (low mid high : ℕ) : ℕ → List ℕ
  | 0 => [1]
  | k + 1 =>
    let previous := blocks low mid high k
    addBlocks (previous.map (low * ·))
      (addBlocks (0 :: previous.map (mid * ·)) (0 :: 0 :: previous.map (high * ·)))

private theorem eval_blocks (radix low mid high k : ℕ) :
    Nat.ofDigits radix (blocks low mid high k) = (low + mid * radix + high * radix ^ 2) ^ k := by
  induction k with
  | zero => simp [blocks]
  | succ k ih =>
    simp only [blocks, eval_addBlocks, Nat.ofDigits_cons, eval_scale, ih, zero_add]
    rw [pow_succ]
    ring

private theorem nine_of_position (m i : ℕ) (h : m / 10 ^ i % 10 = 9) :
    9 ∈ Nat.digits 10 m := by
  rw [← Nat.getD_digits m i (by decide : 2 ≤ 10)] at h
  cases hget : (Nat.digits 10 m)[i]? with
  | none => simp [List.getD, hget] at h
  | some d =>
    simp [List.getD, hget] at h
    rw [← h]
    exact List.mem_of_getElem? hget

private theorem nine_in_block_eval (e : ℕ) (xs : List ℕ)
    (bound : ∀ d ∈ xs, d < 10 ^ e)
    (witness : ∃ d ∈ xs, ∃ i < e, d / 10 ^ i % 10 = 9) :
    ∃ i : ℕ, Nat.ofDigits (10 ^ e) xs / 10 ^ i % 10 = 9 := by
  induction xs with
  | nil => simp at witness
  | cons d ds ih =>
    have hpos : 0 < 10 ^ e := pow_pos (by decide) _
    have hd := bound d (by simp)
    obtain ⟨z, hz, i, hie, h9⟩ := witness
    rw [List.mem_cons] at hz
    rcases hz with rfl | hz
    · refine ⟨i, ?_⟩
      rw [Nat.ofDigits_cons, show 10 ^ e = 10 ^ i * 10 ^ (e - i) by
        rw [← pow_add, Nat.add_sub_of_le hie.le]]
      rw [mul_assoc, Nat.add_mul_div_left _ _ (pow_pos (by decide) _)]
      have h10 : 10 ∣ 10 ^ (e - i) := dvd_pow_self 10 (by omega)
      obtain ⟨q, hq⟩ := h10
      rw [hq, mul_assoc, Nat.add_mul_mod_self_left]
      exact h9
    · obtain ⟨j, hj⟩ := ih (fun t ht => bound t (List.mem_cons_of_mem d ht)) ⟨z, hz, i, hie, h9⟩
      refine ⟨e + j, ?_⟩
      rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.ofDigits_cons,
        Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hd, zero_add]
      exact hj

private def wideCell (low mid high k : ℕ) : Prop :=
  let ds := blocks low mid high k
  (∀ d ∈ ds, d < 1000000) ∧ (∃ d ∈ ds, ∃ i : Fin 6, d / 10 ^ i.val % 10 = 9)

private instance (low mid high k : ℕ) : Decidable (wideCell low mid high k) := by
  unfold wideCell
  infer_instance

set_option maxHeartbeats 10000000 in
private theorem wideTable : ∀ a b c : Fin 9, ∃ k : Fin 7,
    wideCell (a.val + 1) (b.val + 1) (c.val + 1) (k.val + 1) := by
  decide +kernel

set_option maxHeartbeats 10000000 in
private theorem narrowTable : ∀ a b c : Fin 9, ∀ e : Fin 5, ∃ k : Fin 7,
    9 ∈ Nat.digits 10
      (((a.val + 1) + (b.val + 1) * 10 ^ (e.val + 1) +
        (c.val + 1) * (10 ^ (e.val + 1)) ^ 2) ^ (k.val + 1)) := by
  decide +kernel

/-- With three positive digits at equally spaced positions and no trailing
zeros, some positive exponent at most seven has a decimal nine. -/
theorem three_spaced (a b c e : ℕ) (ha : 1 ≤ a) (ha' : a ≤ 9)
    (hb : 1 ≤ b) (hb' : b ≤ 9) (hc : 1 ≤ c) (hc' : c ≤ 9) (he : 1 ≤ e) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 7 ∧
      9 ∈ Nat.digits 10 ((a + b * 10 ^ e + c * (10 ^ e) ^ 2) ^ k) := by
  let a' : Fin 9 := ⟨a - 1, by omega⟩
  let b' : Fin 9 := ⟨b - 1, by omega⟩
  let c' : Fin 9 := ⟨c - 1, by omega⟩
  have ea : a'.val + 1 = a := by change a - 1 + 1 = a; omega
  have eb : b'.val + 1 = b := by change b - 1 + 1 = b; omega
  have ec : c'.val + 1 = c := by change c - 1 + 1 = c; omega
  by_cases hw : e < 6
  · let e' : Fin 5 := ⟨e - 1, by omega⟩
    have ee : e'.val + 1 = e := by change e - 1 + 1 = e; omega
    obtain ⟨k, hk⟩ := narrowTable a' b' c' e'
    rw [ea, eb, ec, ee] at hk
    exact ⟨k.val + 1, by omega, by omega, hk⟩
  · obtain ⟨k, hk⟩ := wideTable a' b' c'
    rw [ea, eb, ec] at hk
    obtain ⟨hbound, d, hd, i, hi⟩ := hk
    have hlarge : 1000000 ≤ 10 ^ e :=
      Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : 6 ≤ e)
    obtain ⟨j, hj⟩ := nine_in_block_eval e (blocks a b c (k.val + 1))
      (fun z hz => lt_of_lt_of_le (hbound z hz) hlarge)
      ⟨d, hd, i.val, by omega, hi⟩
    rw [eval_blocks] at hj
    exact ⟨k.val + 1, by omega, by omega, nine_of_position _ j hj⟩

theorem trailing_zeros {n j : ℕ} (hn : 0 < n) (k : ℕ)
    (nine : 9 ∈ Nat.digits 10 (n ^ k)) :
    9 ∈ Nat.digits 10 ((n * 10 ^ j) ^ k) := by
  rw [mul_pow, ← pow_mul]
  induction (j * k) with
  | zero => simpa using nine
  | succ i ih =>
    have hpos : 0 < n ^ k * 10 ^ i := mul_pos (pow_pos hn _) (pow_pos (by decide) _)
    rw [pow_succ, ← mul_assoc, Nat.digits_def' (by decide) (by omega)]
    simp only [Nat.mul_mod_left, Nat.mul_div_cancel _ (by decide : 0 < 10)]
    exact List.mem_cons_of_mem _ ih

theorem three_spaced_time (a b c e j : ℕ) (ha : 1 ≤ a) (ha' : a ≤ 9)
    (hb : 1 ≤ b) (hb' : b ≤ 9) (hc : 1 ≤ c) (hc' : c ≤ 9) (he : 1 ≤ e) :
    israelNineTime ((a + b * 10 ^ e + c * (10 ^ e) ^ 2) * 10 ^ j) ≤ 7 := by
  obtain ⟨k, hk, bound, nine⟩ := three_spaced a b c e ha ha' hb hb' hc hc' he
  have nine := trailing_zeros (j := j) (by omega : 0 < a + b * 10 ^ e + c * (10 ^ e) ^ 2) k nine
  have witness : ∃ i : ℕ, 1 ≤ i ∧
      9 ∈ Nat.digits 10 (((a + b * 10 ^ e + c * (10 ^ e) ^ 2) * 10 ^ j) ^ i) := ⟨k, hk, nine⟩
  unfold israelNineTime
  rw [dite_eq_left witness]
  exact_mod_cast le_trans (Nat.find_min' witness ⟨hk, nine⟩) bound

/-- The small endpoint 111 attains the bound seven. -/
theorem sharp_at_111 : israelNineTime 111 = 7 := by
  let P := fun k : ℕ => 1 ≤ k ∧ 9 ∈ Nat.digits 10 (111 ^ k)
  have h7 : P 7 := by decide
  have h : ∃ k, P k := ⟨7, h7⟩
  unfold israelNineTime
  rw [dite_eq_left h]
  have eq : Nat.find h = 7 := by
    apply le_antisymm (Nat.find_min' h h7)
    by_contra! lt
    have impossible : ∀ k : Fin 7, ¬ P k := by decide
    exact impossible ⟨Nat.find h, lt⟩ (Nat.find_spec h)
  rw [eq]
  rfl

end ThreeSpaced

#print axioms ThreeSpaced.three_spaced
#print axioms ThreeSpaced.three_spaced_time
#print axioms ThreeSpaced.sharp_at_111
