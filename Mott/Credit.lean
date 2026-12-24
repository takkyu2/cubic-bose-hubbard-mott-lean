module

public import Mott.Priority

/-! An exchange places one spare line at an unmarked port while preserving its position in the accounting order. -/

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
theorem index_before : focus F p w e = rank p w a := by
  cases e with
  | inl x => rw [focus_start,(s.start x rfl).1]
  | inr y =>
    have hm : a ∈ line F p w (.inr y) := mem_line.mpr ⟨s.first_hit,s.toChange.toCut.first⟩
    obtain ⟨v,hv,hr⟩ := first_mem (show (line F p w (.inr y)).Nonempty from ⟨a,hm⟩)
    exact le_antisymm (first_le hm) (((s.stop y rfl).2 v hv).trans_eq hr)

theorem owner_new : owner (shorten w a b) e = a := by
  cases e with
  | inl x => exact (s.start x rfl).1.symm
  | inr y =>
    rw [owner_sink,Equiv.symm_apply_eq,shorten_at]
    exact (s.stop y rfl).1.symm

theorem relevant_new : relevant F p (shorten w a b) e :=
  ⟨s.high,by rw [s.owner_new]; exact s.toChange.toCut.saved⟩

theorem spare_new : b ∈ spare F p (shorten w a b) e :=
  mem_spare.mpr ⟨s.toChange.common.2,s.toChange.toCut.dropped⟩

theorem unmarked_new (hw : Good F w) : ¬ marked F p (shorten w a b) e := by
  have hc := s.toChange.toCut
  cases e with
  | inl x =>
    change ¬∃ i ∈ line F p (shorten w a b) (.inl x),
      rank p (shorten w a b) x < rank p (shorten w a b) i
    rintro ⟨i,hi,hl⟩
    obtain ⟨hx,hmax⟩ := s.start x rfl
    obtain ⟨hi,ho⟩ := mem_line.mp hi
    obtain ⟨hu,hj⟩ := hc.retained ho
    have hk := (s.toChange.at_or_before le_rfl i).mp hi
    have hh := hmax i (mem_line.mpr ⟨hk,hu⟩)
    rw [← hx,hc.rank_eq] at hl
    exact hl.not_ge ((hc.kept_iff i).mpr (hj.resolve_right hh.not_gt))
  | inr y =>
    rw [marked_end y (s.toChange.valid hw) s.relevant_new]
    rintro ⟨i,hi,hl⟩
    obtain ⟨hi,ho⟩ := mem_line.mp hi
    have he : (shorten w a b).symm y = a := s.owner_new
    rw [he,hc.rank_eq] at hl
    have hk := (s.toChange.at_or_before le_rfl i).mp hi
    exact ((hc.past_iff i).mp hl).not_ge ((s.stop y rfl).2 i
      (mem_line.mpr ⟨hk,(hc.retained ho).1⟩))

omit [DecidableEq V] in
theorem key_before : key F p w e = tick (rank p w a) F e := by
  rw [key,s.index_before]; rfl

theorem key_after (hw : Good F w) :
    key F p (shorten w a b) e = tick (rank p w a) F e := by
  rw [key,unmarked_owner (s.toChange.valid hw) s.relevant_new (s.unmarked_new hw),
    s.owner_new,s.toChange.toCut.rank_eq]; rfl

theorem live_old (hf : relevant F p (shorten w a b) f) : relevant F p w f := by
  refine ⟨hf.1,?_⟩
  have hh := hf.2
  cases f with
  | inl x => exact (s.toChange.toCut.retained hh).1
  | inr y =>
    rw [owner_sink] at hh ⊢
    have hu := (live_step p (shorten w a b) _).mpr hh
    rw [Equiv.apply_symm_apply] at hu
    apply (live_step _ _ _).mp
    rw [Equiv.apply_symm_apply]
    exact (s.toChange.toCut.retained hu).1

theorem index_ne (hv : rank p w v < rank p w a) :
    shorten w a b v = w v := s.toChange.toCut.fixed hv


theorem prefix_hit {y : V} (ht : tick (rank p w v) F (.inr y) < tick (rank p w a) F e) :
    hit F (shorten w a b) v (.inr y) ↔ hit F w v (.inr y) := by
  rcases tick_lt.mp ht with h|⟨h,hf⟩
  · simp only [hit,s.index_ne h]
  cases e with
  | inl x => simp [subTime] at hf
  | inr z =>
    simp only [subTime,Sum.elim_inr] at hf
    exact s.toChange.at_or_before (by omega) v

theorem old_start_plain (x : V)
    (he : key F p w (.inl x) < key F p w e)
    (hu : ¬ marked F p w (.inl x)) :
    ¬ marked F p (shorten w a b) (.inl x) := by
  have hc := s.toChange.toCut
  have hxa : rank p w x ≤ rank p w a := by
    rw [s.key_before] at he
    exact (Prod.Lex.lt_iff'.mp he).1
  change ¬∃ i ∈ line F p (shorten w a b) (.inl x),
    rank p (shorten w a b) x < rank p (shorten w a b) i
  rintro ⟨i,hi,hl⟩
  obtain ⟨hi,ho⟩ := mem_line.mp hi
  have ho' := (hc.retained ho).1
  have hx : rank p w x < rank p w i := by
    by_contra! hn
    rw [(hc.kept hxa).2,(hc.kept (hn.trans hxa)).2] at hl
    exact hn.not_gt hl
  apply hu
  by_cases ha : i = a
  · subst i
    rcases le_total (F.time (.inl x)) (F.time e) with h|h
    · exact ⟨a,mem_line.mpr ⟨(s.toChange.at_or_before h _).mp hi,hc.first⟩,hx⟩
    have hb := (s.toChange.later h _).mp hi
    rw [Equiv.swap_apply_left] at hb
    exact ⟨b,mem_line.mpr ⟨hb,hc.last⟩,hx.trans hc.earlier⟩
  have hb : i ≠ b := by rintro rfl; exact hc.dropped ho
  rw [hit,shorten_other ha hb] at hi
  exact ⟨i,mem_line.mpr ⟨hi,ho'⟩,hx⟩

end Selection

end Mott.Switching
