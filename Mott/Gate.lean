module

public import Mott.Fare

/-! The availability test at the initial point of the last segment. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Walk.Advance

open Kernel Refined

variable {L n : ℕ}

theorem guard_plus (x : Route L n) (a : Site L) (S : Done n)
    (h : allowed (grow x a) (insert ((ext n).f (Fin.last n)) ((ext n).off S))) :
    a ∉ seen x (down S) n := by
  let T := insert ((ext n).f (Fin.last n)) ((ext n).off S)
  have he : shorten T = insert (Fin.last n) S := by simp [T,shorten]
  have hu : Fin.last n ∈ up T := by rw [new_up]; simp [T,((ext n).other _).symm]
  rw [allowed,decide_eq_true_eq] at h
  intro ha
  obtain ⟨i,hi,_,rfl⟩ := (mem_seen _ _ _ _).mp ha
  have hdown : i.castSucc ∈ down T := by
    rw [old_down,he]
    obtain ⟨hp,hq⟩ := (mem_down _ _).mp hi
    simp [hp,hq,Fin.castSucc_ne_last]
  have hbad := h i.castSucc hdown (Fin.last n) (mem_union_left _ hu)
    (by rw [grow_old,grow_new])
  exact Fin.castSucc_ne_last i hbad

theorem guard_minus (x : Route L n) (a : Site L) (S : Done n)
    (hp : Fin.last n ∉ S) (h : allowed (grow x a) ((ext n).on S)) :
    ¬ (a ∈ seen x (down S) n ∨ a ∈ seen x (up S) n) := by
  have hd : Fin.last n ∈ down ((ext n).on S) := by rw [new_down]; simp [hp]
  rw [allowed,decide_eq_true_eq] at h
  have bad (i : Fin n) (hi : i ∈ up S ∪ down S) (e : x i = a) : False := by
    have hbad := h (Fin.last n) hd i.castSucc (by
      simp only [mem_union,old_up,old_down,shorten,Extra.pull_on]; exact mem_union.mp hi)
      (by rw [grow_old,grow_new,e])
    exact Fin.castSucc_ne_last i hbad.symm
  rintro (hdn|hup)
  · obtain ⟨i,hi,_,e⟩ := (mem_seen _ _ _ _).mp hdn
    exact bad i (mem_union_right _ hi) e
  obtain ⟨i,hi,_,e⟩ := (mem_seen _ _ _ _).mp hup
  exact bad i (mem_union_left _ hi) e

theorem raw_old (x : Route L n) (a : Site L) (T : Done (n+1)) (i : Event n)
    (h : allowed (grow x a) T ∧ allowed (grow x a) (insert ((ext n).f i) T)) :
    allowed x (shorten T) ∧ allowed x (insert i (shorten T)) := by
  refine ⟨(initial x a).ok T h.1,?_⟩
  rw [shorten,← pull_insert]
  exact (initial x a).ok _ h.2

theorem event_fare (x : Route L n) (a : Site L) (T : Done (n+1)) :
    (paid (grow x a) a).edge T ((ext n).f (Fin.last n)) =
      if allowed (grow x a) T ∧ allowed (grow x a) (insert ((ext n).f (Fin.last n)) T) then
        (if (ext n).q ∈ T then (1:ℝ) else 2) else 0 := by
  have he : (ext n).f (Fin.last n) = (Fin.last n).castSucc := rfl
  simp only [paid,he,Fin.castSucc_ne_last,ite_false,mul_one,raw,arise_step]
  rfl

theorem price_upper (x : Route L n) (a : Site L) (S : Done n) (hp : Fin.last n ∉ S) :
    Trim.price (paid (grow x a) a) (ext n) (Fin.last n) X Y S ≤
      raw x S (Fin.last n) * chance (seen x (up S) n) (seen x (down S) n) a := by
  rw [Trim.price,event_fare,event_fare,ite_eq_left (Extra.q_on _ _),
    ite_eq_right (Extra.q_off _ _),chance,mul_add]
  apply add_le_add
  · split
    · rename_i h
      have ha := raw_old x a _ _ h
      simp only [shorten,Extra.pull_off] at ha
      rw [ite_eq_right (guard_plus x a S h.2),raw,ite_eq_left ha,arise_last,one_mul]
    rw [zero_div]
    apply mul_nonneg (raw_nn _ _ _)
    split <;> norm_num [X]
  split
  · rename_i h
    have ha := raw_old x a _ _ h
    simp only [shorten,Extra.pull_on] at ha
    rw [ite_eq_right (guard_minus x a S hp h.1),raw,ite_eq_left ha,arise_last,one_mul]
  rw [zero_div]
  apply mul_nonneg (raw_nn _ _ _)
  split <;> norm_num [Y]

theorem marginal (x : Route L n) (b : Site L) :
    ∑ d, (paid (grow x (hopTo b d)) (hopTo b d)).value ≤ (paid x b).value := by
  apply Trim.family (fun d => trim x (hopTo b d) b)
  intro S hp
  apply le_trans (sum_le_sum fun d _ => price_upper x (hopTo b d) S hp)
  simp only [← mul_sum,paid,ite_true]
  apply mul_le_mul_of_nonneg_left _ (raw_nn _ _ _)
  exact le_add_of_nonneg_right (by norm_num [eps,X])

end Mott.Walk.Advance
