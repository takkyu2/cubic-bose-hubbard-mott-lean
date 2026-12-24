module

public import Mott.Layout

/-! A physical trace from unit filling to unit filling realizes all hypotheses of the occupation film. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset

namespace Mott.Bath

variable {L N n : ℕ}

open Walk Walk.Advance Switching

variable {x y : Site L} {f : Fin n → Act L} {d : Config L → ℝ}
  {u v : Config L} {c : ℝ} {h : ℕ → Config L}

namespace Layout

variable (F : Layout f)

variable (r : Trace x y d f u v c h)

include r

theorem add_step : ∀ a, h (F.add.val+1) a = h F.add a + if a = x then 1 else 0 := by
  have he := r.step F.add
  rw [(F.raise _).mpr rfl] at he
  exact he

theorem sub_step : ∀ a, h F.sub a = h (F.sub.val+1) a + if a = y then 1 else 0 := by
  have he := r.step F.sub
  rw [(F.drop _).mpr rfl] at he
  exact he

theorem hop_step {i : F.V} (hi : i ≠ F.p) :
    ∀ a, h i.val a + (if a = dst (F.edge i) then 1 else 0) =
      h (i.val.val+1) a + (if a = src (F.edge i) then 1 else 0) := by
  have he := r.step i.val
  rw [F.label hi] at he
  exact he

theorem still (t : ℕ) (a : Site L) (hn : ∀ e, F.moment e = t → F.place x y e ≠ a) :
    h (t+1) a = h t a := by
  by_cases ht : t < n
  · by_cases he : (⟨t,ht⟩ : Fin n) = F.sub
    · have hs := F.sub_step r a
      have ha := hn (.inr F.p) (by simp [moment,← he])
      have hy : y ≠ a := by simpa [place] using ha
      rw [← he,ite_eq_right hy.symm,Nat.add_zero] at hs
      exact hs.symm
    let i : F.V := ⟨⟨t,ht⟩,F.mem.mpr he⟩
    by_cases hi : i = F.p
    · have ha := hn (.inl i) rfl
      have hx : x ≠ a := by simpa [place,hi] using ha
      have hh := F.add_step r a
      have he' : F.add.val = t := congrArg (fun j : F.V => j.val.val) hi.symm
      rwa [he',ite_eq_right hx.symm,Nat.add_zero] at hh
    have hd : dst (F.edge i) ≠ a := by simpa [place,hi] using hn (.inl i) rfl
    have hs : src (F.edge i) ≠ a := by
      simpa [place,hi] using hn (.inr i) (by rw [moment,Sum.elim_inr,F.sink_ne hi])
    have hh := F.hop_step r hi a
    rw [ite_eq_right hd.symm,ite_eq_right hs.symm,Nat.add_zero,Nat.add_zero] at hh
    exact hh.symm
  rw [r.rest _ (by omega),r.rest _ (by omega)]

theorem runs (hu : ∀ i, u i = 1) (hv : ∀ i, v i = 1) :
    (F.film x y h).Runs h where
  start := by rw [r.first]; exact hu
  finish := ⟨n,(F.complete x y h).bound,by rw [r.rest _ le_rfl]; exact hv⟩
  up := by
    intro i
    refine ⟨rfl,?_⟩
    by_cases hi : i = F.p
    · subst i
      simpa [film,moment,place,level,p] using F.add_step r x
    have hs := F.hop_step r hi (dst (F.edge i))
    rw [ite_eq_left rfl,ite_eq_right (src_ne_dst _).symm,Nat.add_zero] at hs
    simpa [film,moment,place,level,hi] using hs.symm
  down := by
    intro i
    refine ⟨?_,rfl⟩
    by_cases hi : i = F.p
    · subst i
      simpa [film,moment,place,level] using F.sub_step r y
    have hs := F.hop_step r hi (src (F.edge i))
    rw [ite_eq_right (src_ne_dst _),ite_eq_left rfl,Nat.add_zero] at hs
    simpa [film,moment,place,level,hi,F.sink_ne hi] using hs
  still := F.still r

end Layout

end Mott.Bath
