module

public import Mott.Chance

/-! Payment at the final endpoint, with pre- and post-jump coexistence tests. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Walk.Advance

open Kernel Refined

variable {L n : ℕ}

def arise (S : Done n) (i : Event n) :=
  if (departure S i).Nonempty then (2:ℝ) else 1

theorem arise_nn (S : Done n) (i : Event n) : 0 ≤ arise S i := by
  unfold arise; split <;> norm_num

theorem arise_last (S : Done n) : arise S (Fin.last n) = 1 := by
  have h : ¬ (departure S (Fin.last n)).Nonempty := by
    rintro ⟨i,hi⟩
    exact Fin.castSucc_ne_last i ((mem_departure _ _ _).mp hi).1
  exact ite_eq_right h

theorem arise_step (S : Done n) (i : Fin n) :
    arise S i.castSucc = (if i.succ ∈ S then (1:ℝ) else 2) := by
  have h : (departure S i.castSucc).Nonempty ↔ i.succ ∉ S := by
    constructor
    · rintro ⟨j,hj⟩
      obtain ⟨he,hne⟩ := (mem_departure _ _ _).mp hj
      rwa [Fin.castSucc_injective _ he] at hne
    exact fun hi => ⟨i,(mem_departure _ _ _).mpr ⟨rfl,hi⟩⟩
  simp only [arise,h,ite_not]

def raw (x : Route L n) (S : Done n) (i : Event n) :=
  if allowed x S ∧ allowed x (insert i S) then arise S i else 0

theorem raw_nn (x : Route L n) (S : Done n) (i : Event n) : 0 ≤ raw x S i := by
  unfold raw; split
  · exact arise_nn _ _
  exact le_rfl

def bonus (x : Route L n) (a : Site L) (S : Done n) := avail x S n a + eps / X

theorem bonus_pos (x : Route L n) (a : Site L) (S : Done n) : 0 < bonus x a S :=
  add_pos_of_nonneg_of_pos (avail_nn _ _ _ _) (div_pos eps_pos (by norm_num [X]))

def free (x : Route L n) : Clock (Event n) where
  rate := holding x
  edge := raw x
  empty := by simp [holding,single]
  full := by simp [holding,single]
  positive _ := holding_pos _
  nonneg := raw_nn x

def paid (x : Route L n) (a : Site L) : Clock (Event n) :=
  { free x with
    edge := fun S i => raw x S i * (if i = Fin.last n then bonus x a S else 1)
    nonneg := by
      intro S i
      apply mul_nonneg (raw_nn x S i)
      split
      · exact (bonus_pos _ _ _).le
      norm_num }

theorem paid_old (x : Route L n) (a b : Site L) (S : Done (n+1))
    (i : Event n) (hi : i ≠ Fin.last n) :
    (paid (grow x a) a).edge S ((ext n).f i) ≤ (paid x b).edge (shorten S) i := by
  change raw (grow x a) S i.castSucc * _ ≤ raw x (shorten S) i * _
  simp only [ext,Fin.castSucc_ne_last,hi,ite_false,mul_one,Function.Embedding.coeFn_mk]
  by_cases h : allowed (grow x a) S ∧ allowed (grow x a) (insert i.castSucc S)
  · have hs := (initial x a).ok S h.1
    have ht : allowed x (insert i (shorten S)) := by
      have he : insert i (shorten S) = pull (ext n).f (insert i.castSucc S) := (pull_insert _ _ _).symm
      rw [he]; exact (initial x a).ok _ h.2
    rw [raw,ite_eq_left h,raw,ite_eq_left ⟨hs,ht⟩]
    obtain ⟨j,rfl⟩ : ∃ j : Fin n, j.castSucc = i := ⟨i.castPred hi,Fin.castSucc_castPred i hi⟩
    simp only [arise_step,mem_shorten]
    exact le_rfl
  rw [raw,ite_eq_right h]
  exact raw_nn _ _ _

theorem paid_last (x : Route L n) (a : Site L) (S : Done (n+1)) :
    (paid (grow x a) a).edge S (ext n).q ≤ bonus x a (shorten S) := by
  change raw _ _ (Fin.last _) * (if Fin.last _ = Fin.last _ then _ else _) ≤ _
  rw [ite_eq_left rfl,raw,arise_last]
  by_cases h : allowed (grow x a) S ∧ allowed (grow x a) (insert (Fin.last (n+1)) S)
  · rw [ite_eq_left h,one_mul,bonus,avail_self]; exact le_rfl
  rw [ite_eq_right h,zero_mul]
  exact (bonus_pos _ _ _).le

theorem rev_old (x : Route L n) (a b : Site L) (S : Done (n+1))
    (i : Event n) (hi : i ≠ Fin.last n) :
    (paid (grow x a) a).reverse.edge S ((ext n).f i) ≤
      (paid x b).reverse.edge (shorten S) i := by
  have h := paid_old x a b (insert ((ext n).f i) S)ᶜ i hi
  simpa only [shorten,pull_compl,pull_insert,Clock.reverse] using h

theorem lower_hole (x : Route L n) (a b : Site L) :
    Tail (paid x b) (paid (grow x a) a) (ext n) (Fin.last n) Y where
  pos := by norm_num [Y]
  step S i hi _ := paid_old x a b S i hi
  rate S hp := by
    change holding x (shorten S) + _ ≤ holding (grow x a) S
    rw [holding_grow]
    simp only [new_up,new_down]
    simp only [hp,false_and,ite_false,add_zero,not_false_eq_true,true_and]
    split
    · apply add_le_add le_rfl
      have he := paid_last x a (S.erase (ext n).q)
      have hs : shorten (S.erase (ext n).q) = shorten S := pull_erase_other _ _ (ext n).other
      rw [hs,bonus] at he
      have hn := mul_le_mul_of_nonneg_left he (show 0 ≤ Y by norm_num [Y])
      apply hn.trans
      rw [mul_add]
      exact add_le_add le_rfl (by norm_num [X,Y,eps])
    exact le_rfl

theorem lower_particle (x : Route L n) (a b : Site L) :
    Tail (paid x b).reverse (paid (grow x a) a).reverse (ext n) (Fin.last n) X where
  pos := by norm_num [X]
  step S i hi _ := rev_old x a b S i hi
  rate S hp := by
    have hc : (ext n).f (Fin.last n) ∈ Sᶜ := mem_compl.mpr hp
    have hs : shorten Sᶜ = (pull (ext n).f S)ᶜ := pull_compl _ _
    change holding x (pull (ext n).f S)ᶜ + _ ≤ holding (grow x a) Sᶜ
    rw [holding_grow]
    simp only [new_up,new_down]
    simp only [hc,true_and,not_true_eq_false,false_and,ite_false,add_zero,← hs]
    simp only [mem_compl,not_not]
    split
    · rename_i hq
      apply add_le_add le_rfl
      change X*(paid _ _).edge (insert (ext n).q (S.erase (ext n).q))ᶜ _ ≤ _
      rw [insert_erase hq]
      apply le_trans (mul_le_mul_of_nonneg_left (paid_last x a Sᶜ)
        (show 0 ≤ X by norm_num [X]))
      rw [bonus,mul_add,mul_div_cancel₀ _ (show X ≠ 0 by norm_num [X])]
    exact le_rfl

theorem trim (x : Route L n) (a b : Site L) :
    Trim (paid x b) (paid (grow x a) a) (ext n) (Fin.last n) X Y :=
  ⟨lower_hole x a b,lower_particle x a b⟩

end Mott.Walk.Advance
