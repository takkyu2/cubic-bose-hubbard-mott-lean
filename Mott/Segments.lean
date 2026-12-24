module

public import Mott.Triples

/-! Labeled hopping segments and the two insertions. The intermediate states in a nonzero term are unique. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset

namespace Mott.Bath

variable {L N n : ℕ}

open Walk Walk.Advance Switching

variable {M K : ℕ} {x y : Site L} {d : Config L → ℝ}
  {l k : List (Act L)} {a : Act L}
  {A : Matrix (Fock L N) (Fock L M) ℝ}
  {U : Matrix (Fock L M) (Fock L K) ℝ}

def Segment (x y : Site L) (d : Config L → ℝ) (l : List (Act L))
    (A : Matrix (Fock L N) (Fock L M) ℝ) :=
  ∀ m n, A m n ≠ 0 → Track x y d l (occ m) (occ n) (A m n)

def Insert (x y : Site L) (a : Act L) (U : Matrix (Fock L M) (Fock L K) ℝ) :=
  ∀ m n, U m n ≠ 0 → Jumps x y a (occ m) (occ n) ∧ U m n = factorAt x y a (occ m) (occ n)

theorem Segment.only (sa : Segment x y d l A) (m : Fock L N) {n k : Fock L M}
    (hn : A m n ≠ 0) (hk : A m k ≠ 0) : n = k :=
  occ_injective ((sa _ _ hn).unique (sa _ _ hk)).1

theorem Insert.only (su : Insert x y a U) (m : Fock L M) {n k : Fock L K}
    (hn : U m n ≠ 0) (hk : U m k ≠ 0) : n = k :=
  occ_injective ((su _ _ hn).1.unique (su _ _ hk).1)

theorem Segment.connect {P : ℕ} {B : Matrix (Fock L K) (Fock L P) ℝ}
    (sa : Segment x y d l A) (su : Insert x y a U) (sb : Segment x y d k B) :
    Segment x y d (l ++ a::k) (A * (U * B)) := by
  intro m n h
  rw [Matrix.mul_apply] at h ⊢
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨hai,hui⟩ := mul_ne_zero_iff.mp hi
  rw [Fintype.sum_eq_single i (fun i' hh => by
    rw [show A m i' = 0 from by_contra fun hn => hh (sa.only m hn hai),zero_mul]),
    Matrix.mul_apply]
  rw [Matrix.mul_apply] at hui
  obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero hui
  obtain ⟨huj,hbj⟩ := mul_ne_zero_iff.mp hj
  rw [Fintype.sum_eq_single j (fun j' hh => by
    rw [show U i j' = 0 from by_contra fun hn => hh (su.only i hn huj),zero_mul]),
    (su _ _ huj).2,← mul_assoc]
  exact (sa _ _ hai).connect (su _ _ huj).1 (sb _ _ hbj)

theorem insert_up (x y : Site L) (N : ℕ) :
    Insert x y (.inl true) (ann N x) := by
  intro m n h
  have he : x ::ₛ m = n := by_contra fun hn => h (by simp [ann,hn])
  subst n
  exact ⟨fun c => occ_cons_nat _ _ _,by simp [ann,factorAt,bose]⟩

theorem insert_down (x y : Site L) (N : ℕ) :
    Insert x y (.inl false) (ann N y)ᵀ := by
  intro m n h
  have he : y ::ₛ n = m := by_contra fun hn => h (by simp [ann,hn])
  subst m
  exact ⟨fun c => occ_cons_nat _ _ _,by simp [ann,factorAt,bose]⟩

theorem coeff_factor {m : Fock L N} {e : Edge L} (hc : coeff m e ≠ 0) (x y : Site L) :
    coeff m e = factorAt x y (.inr e) (occ m) (occ (occupied m e)) := by
  have he := coeff_occ hc (src e)
  rw [ite_eq_right (src_ne_dst _),ite_eq_left rfl,Nat.add_zero] at he
  rw [coeff_value,he,factorAt,bose,bose,Nat.cast_add,Nat.cast_one,Real.sqrt_mul (by positivity),
    mul_comm]

def mono (N : ℕ) (g b ε : ℝ) (l : List (Edge L)) : Op L N :=
  Matrix.of fun m n => history g b ε n l m

theorem mono_segment {g b ε : ℝ} (hb : b ≤ E L N g) (hε : 0 < ε)
    (hd : ∀ m : Fock L N, d (occ m) = denom g b ε m) (l : List (Edge L)) :
    Segment x y d (plain l) (mono N g b ε l) := by
  intro m n h
  change history g b ε n l m ≠ 0 at h
  change Track _ _ _ _ _ _ (history _ _ _ _ _ _)
  induction l generalizing m with
  | nil =>
    rw [hist_nil,Matrix.one_apply] at h ⊢
    by_cases he : m = n
    · subst n
      rw [ite_eq_left rfl,one_div,← hd]
      exact Track.nil _ (by rw [hd]; exact denom_pos hb hε _)
    simp [he] at h
  | cons e l ih =>
    rw [hist_cons] at h ⊢
    have he := mul_ne_zero_iff.mp (left_ne_zero_of_mul (by simpa [div_eq_mul_inv] using h :
      (coeff m e * history g b ε n l (occupied m e)) * (denom g b ε m)⁻¹ ≠ 0))
    rw [coeff_factor he.1 x y,← hd]
    exact .cons (by rw [hd]; exact denom_pos hb hε _) (coeff_occ he.1) (ih _ he.2)

end Mott.Bath
