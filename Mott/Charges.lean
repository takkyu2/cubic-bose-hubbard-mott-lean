module

public import Mott.Credit

/-! An earlier unmarked port stays unmarked, and all earlier surviving debits were already counted. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Switching

variable {V : Type} [Fintype V] [DecidableEq V]

variable {C : Type} {p a b v : V} {w : Wiring V} {F : Board V C} {e f : Port V}

namespace Selection

variable (s : Selection F p w e a b)

include s

omit [DecidableEq V] in
theorem pre_owner {y : V} (ht :
    tick (rank p w (w.symm y)) F (.inr y) < tick (rank p w a) F e) :
    rank p w (w.symm y) < rank p w a := by
  rcases tick_lt.mp ht with h|⟨h,he⟩
  · exact h
  have hc := s.toChange.toCut
  have ha : w.symm y = a :=
    rank_inj (live_before hc.first h.le) hc.first h
  have hl := s.first_hit.2.2.2
  rw [← ha,Equiv.apply_symm_apply] at hl
  cases e with
  | inl x => simp [subTime] at he
  | inr z => simp only [subTime,Sum.elim_inr] at he; omega

theorem old_end_plain (hw : Good F w) {y : V} (hu : ¬marked F p w (.inr y))
    (ht : tick (rank p w (w.symm y)) F (.inr y) < tick (rank p w a) F e)
    (hf : F.high (.inr y)) :
    owner (shorten w a b) (.inr y) = w.symm y ∧ ¬marked F p (shorten w a b) (.inr y) := by
  have hc := s.toChange.toCut
  have hl := s.pre_owner ht
  have he : (shorten w a b).symm y = w.symm y := by
    rw [Equiv.symm_apply_eq,s.index_ne hl,Equiv.apply_symm_apply]
  have hn : relevant F p (shorten w a b) (.inr y) := by
    rw [relevant,owner_sink,he]
    exact ⟨hf,(hc.kept hl.le).1⟩
  refine ⟨he,?_⟩
  rw [marked_end _ (s.toChange.valid hw) hn]
  rintro ⟨i,hi,hrank⟩
  rw [he,(hc.kept hl.le).2] at hrank
  have hj := (hc.past_iff i).mp (hrank.trans hl)
  rw [(hc.kept hj.le).2] at hrank
  obtain ⟨hit',hv⟩ := mem_line.mp hi
  rw [hit,s.index_ne hj] at hit'
  have hi' : i ∈ line F p w (.inr y) := mem_line.mpr ⟨hit',(hc.retained hv).1⟩
  exact hu ((first_le hi').trans_lt hrank)

theorem old_plain (hw : Good F w) (hf : relevant F p w f)
    (ht : key F p w f < key F p w e) (hu : ¬ marked F p w f) :
    relevant F p (shorten w a b) f ∧
      key F p (shorten w a b) f < key F p (shorten w a b) e ∧
      ¬ marked F p (shorten w a b) f := by
  have hk : tick (rank p w (owner w f)) F f < tick (rank p w a) F e := by
    rw [s.key_before,key,unmarked_owner hw hf hu] at ht
    exact ht
  have hl := s.toChange.toCut.kept (v := owner w f) (Prod.Lex.lt_iff'.mp hk).1
  obtain ⟨ho,hp⟩ : owner (shorten w a b) f = owner w f ∧ ¬marked F p (shorten w a b) f := by
    cases f with
    | inl x => exact ⟨rfl,s.old_start_plain x ht hu⟩
    | inr y => exact s.old_end_plain hw hu hk hf.1
  have hr : relevant F p (shorten w a b) f := ⟨hf.1,by rw [ho]; exact hl.1⟩
  refine ⟨hr,?_,hp⟩
  rw [s.key_after hw,key,unmarked_owner (s.toChange.valid hw) hr hp,ho,hl.2]
  exact hk

theorem tick_old {v : V}
    (h : tick (rank p (shorten w a b) v) F f < tick (rank p w a) F e) :
    tick (rank p w v) F f < tick (rank p w a) F e := by
  have hc := s.toChange.toCut
  have hp := (hc.kept_iff v).mp (Prod.Lex.lt_iff'.mp h).1
  rwa [← (hc.kept hp).2]

theorem old_key (hw : Good F w) (hf : relevant F p (shorten w a b) f)
    (ht : key F p (shorten w a b) f < key F p (shorten w a b) e) :
    key F p w f < key F p w e := by
  rw [s.key_before]
  rw [s.key_after hw] at ht
  cases f with
  | inl x => exact s.tick_old (v := x) ht
  | inr y =>
    rw [priority_end hw _ (s.live_old hf)]
    rw [priority_end (s.toChange.valid hw) _ hf] at ht
    obtain ⟨v,hv,hr⟩ := ht
    obtain ⟨hh,hl⟩ := mem_line.mp hv
    have hh' := s.tick_old hr
    exact ⟨v,mem_line.mpr ⟨(s.prefix_hit hh').mp hh,(s.toChange.toCut.retained hl).1⟩,hh'⟩

end Selection

end Mott.Switching
