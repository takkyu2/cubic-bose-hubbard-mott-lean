module

public import Mott.Return

/-! Certified discount on two successive return words and unique closing letter. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Walk

namespace Policy

variable (P : Policy)

def rawD (r : ℕ) (pick : Word → Option Dir) (u : Word) :=
  match pick u with
  | none => 0
  | some c => max (P.T r (P.B r) (u++[c]) - P.J r (u++[c])) 0

def budget (r : ℕ) (pick : Word → Option Dir) (u : Word) :=
  max (P.B r u - P.rawD r pick u / 6) 0

def safe (r : ℕ) (pick : Word → Option Dir) (u : Word) :=
  match pick u with
  | none => 0
  | some c => max (P.T r (P.budget r pick) (u++[c]) - P.J r (u++[c])) 0

variable {P} {r : ℕ} {pick : Word → Option Dir}

theorem rawD_nonneg (P : Policy) (r : ℕ) (pick : Word → Option Dir) (u : Word) :
    0 ≤ P.rawD r pick u := by
  unfold rawD
  split
  · exact le_rfl
  · exact le_max_right _ _

structure Savings (P : Policy) (r : ℕ) (pick : Word → Option Dir) : Prop where
  q : ∀ w : Word, w.length = r → 0 ≤ P.q w
  F : ∀ u : Word, u.length = r+1 → 0 ≤ P.F r u
  d : ∀ u : Word, u.length = r+1 → 0 ≤ P.d u
  check : ∀ u : Word, u.length = r+1 → P.d u ≤ P.safe r pick u

theorem Savings.mono (h : P.Savings r pick) {a : Word} (ha : a.length = r+2)
    {u v : Val} (he : u (a.drop 1) ≤ v (a.drop 1)) : P.T r u a ≤ P.T r v a := by
  have hq := h.q (a.take r) (by simp [ha])
  simp only [T]
  refine mul_le_mul_of_nonneg_left ?_ hq
  split <;> first | exact he | exact le_rfl

theorem Savings.upper (h : P.Savings r pick) {u : Word} (hu : u.length = r+1) :
    P.d u ≤ P.rawD r pick u := by
  refine (h.check _ hu).trans ?_
  unfold safe rawD
  cases pick u with
  | none => exact le_rfl
  | some c =>
    refine max_le_max (sub_le_sub (h.mono (a := u++[c]) (by simp [hu]) ?_) le_rfl) le_rfl
    let w := (u++[c]).drop 1
    have hw : w.length = r+1 := by simp [w,hu]
    have hp := h.F _ hw
    have hh := h.d _ hw
    rw [budget]
    exact max_le (sub_le_self _ (div_nonneg (rawD_nonneg _ _ _ _) (by norm_num)))
      (by unfold Policy.F at hp; change 0 ≤ P.B r w; linarith only [hp,hh])

theorem Savings.lower (h : P.Savings r pick) {u : Word} (hu : u.length = r+1) :
    P.budget r pick u ≤ P.F r u := by
  rw [budget]
  exact max_le (sub_le_sub le_rfl (div_le_div_of_nonneg_right (h.upper hu) (by norm_num))) (h.F _ hu)

/-- The adjacent-word discount test pays for the next word even if it also receives a saving. -/
theorem Savings.rebate (h : P.Savings r pick) (u : Word) (hu : u.length = r+1)
    (hd : 0 < P.d u) :
    ∃ c, P.d u ≤ max (P.T r (P.F r) (u++[c]) - P.J r (u++[c])) 0 := by
  have hc := h.check _ hu
  unfold safe at hc
  cases he : pick u with
  | none => simp only [he] at hc; exact (hd.not_ge hc).elim
  | some c =>
    simp only [he] at hc
    exact ⟨c,hc.trans (max_le_max
      (sub_le_sub (h.mono (a := u++[c]) (by simp [hu]) (h.lower (by simp [hu]))) le_rfl) le_rfl)⟩
end Policy
abbrev Point := Fin 3 → ℤ

def axis (d : Dir) : Fin 3 := ⟨d.val/2,by omega⟩
def sign (d : Dir) : ℤ := if d.val % 2 = 0 then 1 else -1
def step (d : Dir) : Point := Pi.single (axis d) (sign d)

theorem step_inj : Function.Injective step := by
  intro a b he
  have ha : axis a = axis b := by
    by_contra hn
    have h := congrFun he (axis a)
    simp only [step,Pi.single_eq_same,Pi.single_eq_of_ne hn] at h
    unfold sign at h
    split at h <;> norm_num at h
  have hs : sign a = sign b := by simpa [step,ha] using congrFun he (axis b)
  apply Fin.ext
  have hd : a.val/2 = b.val/2 := congrArg Fin.val ha
  unfold sign at hs
  split_ifs at hs <;> omega

def finish (u : Word) : Point := (u.map step).sum

theorem finish_append (u v : Word) : finish (u++v) = finish u + finish v := by
  simp [finish]

theorem unique_return {u : Word} {a b : Dir}
    (ha : finish (u++[a]) = 0) (hb : finish (u++[b]) = 0) : a = b := by
  apply step_inj
  have he := ha.trans hb.symm
  rw [finish_append,finish_append,add_left_cancel_iff] at he
  simpa [finish] using he

/-- The only candidate for the next saving is the cyclic shift. -/
theorem cyclic_return {u : Word} {a b : Dir} (ha : finish (a::u) = 0) :
    finish (u++[b]) = 0 ↔ b = a := by
  have hh : finish (u++[a]) = 0 := by simpa [finish,add_comm] using ha
  exact ⟨fun hb => unique_return hb hh,fun h => h.symm ▸ hh⟩

end Mott.Walk
