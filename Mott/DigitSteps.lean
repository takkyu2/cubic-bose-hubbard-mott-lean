module

public import Mott.PathCodes

/-! Simultaneous computation of all prefix positions, with a check on every carry. -/

@[expose] public section
noncomputable section

open Classical Finset Mott.Walk.Lanes Mott.Walk.Plan.Envelope

namespace Mott.Walk.Plan.Grid

variable {a b d : Dir} {p u v w : Word} {n m i j k x y g s : ℕ} {r : Rates} {G : ℝ}

theorem take_step (w : Word) (hi : i < w.length) :
    w.take i ++ w[i] :: w.drop (i+1) = w := by
  rw [← List.drop_eq_getElem_cons hi,List.take_append_drop]

theorem step_read (h : w.length = m) (ht : i < (p++w).length) :
    lane 64 (index w) (stepValue p m i) = hopCode (p++w)[i] := by
  have hi : index w < 6^m := h ▸ index_lt w
  rw [stepValue]
  split
  · next hp => rw [hop_read hi,List.getElem_append_left hp]
  next hp =>
    rw [List.length_append] at ht
    have he : i-p.length < w.length := by omega
    rw [List.getElem_append_right (by omega)]
    let u := w.take (i-p.length)
    let v := w.drop (i-p.length+1)
    let a := w[i-p.length]
    have hw : u ++ a :: v = w := take_step w he
    have hm : (u ++ a :: v).length = m := by rwa [hw]
    have hv : p.length + m - 1 - i = v.length := by
      rw [show v = w.drop _ from rfl,List.length_drop]
      omega
    rw [hv,← congrArg index hw,fillDigit_word _ _ _ _ hm,hw,hop_read hi]

def totals (p : Word) (m : ℕ) :=
  Nat.rec (motive := fun _ => ℕ) 0 fun j y => y + stepValue p m j

theorem totals_read (p : Word) (h : w.length = m) (hi : i ≤ p.length+m)
    (hm : p.length + m ≤ 15) :
    lane 64 (index w) (totals p m i) = number ((p++w).take i) := by
  induction i generalizing w with
  | zero => simp [totals,number]
  | succ i ih =>
    have he : ∀ j < 6^m, lane 64 j (totals p m i) + lane 64 j (stepValue p m i) < 2^64 := by
      intro j hj
      obtain ⟨v,hv,rfl⟩ := decode_index hj
      have hv' : i < (p++v).length := by rw [List.length_append]; omega
      rw [ih hv (by omega),step_read hv hv']
      have hn := number_max ((p++v).take i)
      rw [List.length_take] at hn
      have := hop_max (p++v)[i]
      omega
    have ht : i < (p++w).length := by rw [List.length_append]; omega
    change lane 64 (index w) (totals p m i + stepValue p m i) = _
    rw [lane_add he (h ▸ index_lt w),ih h (by omega),step_read h ht,
      List.take_succ_eq_append_getElem ht,number_snoc]

def places (p : Word) (m i : ℕ) := totals p m i + repeatValue m (1024*(15-i))

theorem places_read (p : Word) (h : w.length = m) (hi : i ≤ p.length+m)
    (hm : p.length + m ≤ 15) :
    lane 64 (index w) (places p m i) = position ((p++w).take i) := by
  have ht : 1024*(15-i) < 2^64 := by omega
  have he : ∀ j < 6^m, lane 64 j (totals p m i) +
      lane 64 j (repeatValue m (1024*(15-i))) < 2^64 := by
    intro j hj
    obtain ⟨v,hv,rfl⟩ := decode_index hj
    rw [totals_read p hv hi hm,repeat_read hj ht]
    have hn := number_max ((p++v).take i)
    rw [List.length_take] at hn
    omega
  rw [places,lane_add he (h ▸ index_lt w),totals_read p h hi hm,
    repeat_read (h ▸ index_lt w) ht,position,List.length_take,List.length_append,
    min_eq_left (by omega)]

theorem places_bound (hi : i ≤ p.length+m) (hm : p.length+m ≤ 15) (hj : j < 6^m) :
    lane 64 j (places p m i) < 2^15 := by
  obtain ⟨w,h,rfl⟩ := decode_index hj
  rw [places_read p h hi hm]
  exact position_max (by rw [List.length_take]; omega)

end Mott.Walk.Plan.Grid
