module

public import Mott.Flux

/-! Two systems of events sharing one boundary event. Splitting the past avoids a factorial loss. -/

@[expose] public section
noncomputable section

open Classical Finset

namespace Mott.Kernel

variable {ι κ η : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq η]
  [Fintype ι] [Fintype κ] [Fintype η]

def pull (f : κ ↪ ι) (S : Finset ι) : Finset κ := univ.filter fun i => f i ∈ S

omit [DecidableEq κ] [Fintype ι] in
@[simp] theorem mem_pull (f : κ ↪ ι) (S : Finset ι) (i : κ) :
    i ∈ pull f S ↔ f i ∈ S := by simp [pull]

@[simp] theorem pull_compl (f : κ ↪ ι) (S : Finset ι) : pull f Sᶜ = (pull f S)ᶜ := by
  ext; simp

omit [DecidableEq κ] [Fintype ι] in
@[simp] theorem pull_empty (f : κ ↪ ι) : pull f ∅ = ∅ := by ext; simp

omit [DecidableEq κ] in
@[simp] theorem pull_full (f : κ ↪ ι) : pull f univ = univ := by ext; simp

omit [Fintype ι] in
@[simp] theorem pull_erase (f : κ ↪ ι) (S : Finset ι) (i : κ) :
    pull f (S.erase (f i)) = (pull f S).erase i := by ext; simp

omit [Fintype ι] in
@[simp] theorem pull_insert (f : κ ↪ ι) (S : Finset ι) (i : κ) :
    pull f (insert (f i) S) = insert i (pull f S) := by ext; simp

omit [DecidableEq κ] [Fintype ι] in
theorem pull_erase_other (f : κ ↪ ι) (S : Finset ι) {i : ι} (h : ∀ a, f a ≠ i) :
    pull f (S.erase i) = pull f S := by ext; simp [h]

omit [DecidableEq κ] [Fintype ι] in
theorem pull_insert_other (f : κ ↪ ι) (S : Finset ι) {i : ι} (h : ∀ a, f a ≠ i) :
    pull f (insert i S) = pull f S := by ext; simp [h]

structure Join (C : Clock ι) (A : Clock κ) (B : Clock η) where
  l : κ ↪ ι
  r : η ↪ ι
  p : ι
  a : κ
  b : η
  la : l a = p
  rb : r b = p
  cover : ∀ i, (∃ j, l j = i) ∨ (∃ k, r k = i)
  disjoint : ∀ j k, l j = r k → l j = p
  super : ∀ S, A.rate (pull l S) + B.rate (pull r S) ≤ C.rate S
  left : ∀ S j, l j ≠ p → l j ∉ S → C.edge S (l j) ≤ A.edge (pull l S) j
  right : ∀ S k, r k ≠ p → r k ∉ S → C.edge S (r k) ≤ B.edge (pull r S) k
  root : ∀ S, p ∉ S → C.edge S p ≤ A.edge (pull l S) a * B.edge (pull r S) b

namespace Join

variable {C : Clock ι} {A : Clock κ} {B : Clock η} (h : Join C A B)

def reverse : Join C.reverse A.reverse B.reverse where
  l := h.l
  r := h.r
  p := h.p
  a := h.a
  b := h.b
  la := h.la
  rb := h.rb
  cover := h.cover
  disjoint := h.disjoint
  super S := by simpa only [Clock.reverse,pull_compl] using h.super Sᶜ
  left S j hj _ := by
    simpa only [Clock.reverse,pull_compl,pull_insert] using h.left ((insert (h.l j) S)ᶜ) j hj (by simp)
  right S k hk _ := by
    simpa only [Clock.reverse,pull_compl,pull_insert] using h.right ((insert (h.r k) S)ᶜ) k hk (by simp)
  root S _ := by
    have e := h.root ((insert h.p S)ᶜ) (by simp)
    have el : pull h.l (insert h.p S) = insert h.a (pull h.l S) := by rw [← h.la,pull_insert]
    have er : pull h.r (insert h.p S) = insert h.b (pull h.r S) := by rw [← h.rb,pull_insert]
    simpa only [Clock.reverse,pull_compl,el,er] using e

theorem split (S : Finset ι) (hs : h.p ∉ S) (v : ι → ℝ) :
    ∑ i ∈ S, v i = (∑ j ∈ pull h.l S, v (h.l j)) + ∑ k ∈ pull h.r S, v (h.r k) := by
  have he : S = (pull h.l S).map h.l ∪ (pull h.r S).map h.r := by
    ext i
    simp only [mem_union,mem_map,mem_pull]
    constructor
    · intro hi
      rcases h.cover i with ⟨j,rfl⟩|⟨k,rfl⟩
      · exact Or.inl ⟨j,hi,rfl⟩
      · exact Or.inr ⟨k,hi,rfl⟩
    rintro (⟨j,hj,rfl⟩|⟨k,hk,rfl⟩) <;> assumption
  have hd : Disjoint ((pull h.l S).map h.l) ((pull h.r S).map h.r) := by
    rw [disjoint_left]
    intro i hi hi'
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    obtain ⟨k,_,hk⟩ := mem_map.mp hi'
    exact hs (h.disjoint _ _ hk.symm ▸ (mem_pull _ _ _).mp hj)
  conv_lhs => rw [he,sum_union hd,sum_map,sum_map]


theorem past_bound (S : Finset ι) (hp : h.p ∉ S) :
    C.past S ≤ A.past (pull h.l S) * B.past (pull h.r S) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he|hs
    · simp [he]
    have hu : S ≠ univ := by rintro rfl; simp at hp
    have hl : pull h.l S ≠ univ := fun he => hp (h.la ▸ (mem_pull _ _ _).mp (he.symm ▸ mem_univ h.a))
    have hr : pull h.r S ≠ univ := fun he => hp (h.rb ▸ (mem_pull _ _ _).mp (he.symm ▸ mem_univ h.b))
    have : Nonempty κ := ⟨h.a⟩
    have : Nonempty η := ⟨h.b⟩
    apply le_of_mul_le_mul_left _ (C.positive _ hs hu)
    rw [← show C.price S = C.rate S by rw [Clock.price,ite_eq_right hu],← C.forward hs,
      Clock.price,ite_eq_right hu]
    have left : ∑ j ∈ pull h.l S, C.edge (S.erase (h.l j)) (h.l j) * C.past (S.erase (h.l j)) ≤
        A.incoming A.past (pull h.l S) * B.past (pull h.r S) := by
      rw [Clock.incoming,sum_mul]
      refine sum_le_sum fun j hj => ?_
      have hj := (mem_pull _ _ _).mp hj
      have hjp : h.l j ≠ h.p := fun e => hp (e ▸ hj)
      have h1 := h.left (S.erase (h.l j)) j hjp (notMem_erase _ _)
      have h2 := ih _ (erase_ssubset hj) (mt mem_of_mem_erase hp)
      have he : ∀ k, h.r k ≠ h.l j := fun k e => hjp (h.disjoint _ _ e.symm)
      rw [pull_erase] at h1
      rw [pull_erase,pull_erase_other _ _ he] at h2
      rw [mul_assoc]
      exact mul_le_mul h1 h2 (C.past_nn _) (A.nonneg _ _)
    have right : ∑ k ∈ pull h.r S, C.edge (S.erase (h.r k)) (h.r k) * C.past (S.erase (h.r k)) ≤
        A.past (pull h.l S) * B.incoming B.past (pull h.r S) := by
      rw [Clock.incoming,mul_sum]
      refine sum_le_sum fun k hk => ?_
      have hk := (mem_pull _ _ _).mp hk
      have hkp : h.r k ≠ h.p := fun e => hp (e ▸ hk)
      have h1 := h.right (S.erase (h.r k)) k hkp (notMem_erase _ _)
      have h2 := ih _ (erase_ssubset hk) (mt mem_of_mem_erase hp)
      have he : ∀ j, h.l j ≠ h.r k := fun j e => hkp (e.symm.trans (h.disjoint _ _ e))
      rw [pull_erase] at h1
      rw [pull_erase,pull_erase_other _ _ he] at h2
      rw [mul_left_comm (A.past _)]
      exact mul_le_mul h1 h2 (C.past_nn _) (B.nonneg _ _)
    rw [Clock.incoming,h.split S hp]
    refine (add_le_add left right).trans ?_
    rw [A.forward_eq,B.forward_eq,ite_eq_right hl,ite_eq_right hr,add_zero,add_zero]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (h.super S)
      (mul_nonneg (A.past_nn _) (B.past_nn _)))

theorem future_bound (S : Finset ι) (hp : h.p ∈ S) :
    C.future S ≤ A.future (pull h.l S) * B.future (pull h.r S) := by
  have hh : h.p ∉ Sᶜ := notMem_compl.mpr hp
  have he := h.reverse.past_bound _ hh
  change C.reverse.past Sᶜ ≤ A.reverse.past (pull h.l Sᶜ) * B.reverse.past (pull h.r Sᶜ) at he
  simpa only [Clock.future,pull_compl] using he

theorem crossing_bound (S : Finset ι) :
    C.crossing h.p S ≤ A.crossing h.a (pull h.l S) * B.crossing h.b (pull h.r S) := by
  by_cases hs : h.p ∈ S
  · simp [Clock.crossing,h.la,h.rb,hs]
  simp only [Clock.crossing,mem_pull,h.la,h.rb,ite_eq_right hs]
  have hf := h.future_bound (insert h.p S) (mem_insert_self _ _)
  have el : pull h.l (insert h.p S) = insert h.a (pull h.l S) := by rw [← h.la,pull_insert]
  have er : pull h.r (insert h.p S) = insert h.b (pull h.r S) := by rw [← h.rb,pull_insert]
  rw [el,er] at hf
  refine (mul_le_mul (mul_le_mul (h.past_bound S hs) (h.root S hs) (C.nonneg _ _)
    (mul_nonneg (A.past_nn _) (B.past_nn _))) hf (C.future_nn _)
    (mul_nonneg (mul_nonneg (A.past_nn _) (B.past_nn _))
      (mul_nonneg (A.nonneg _ _) (B.nonneg _ _)))).trans_eq ?_
  ring

theorem inj : Function.Injective (fun S => (pull h.l S,pull h.r S)) := by
  intro S T he
  simp only [Prod.mk.injEq] at he
  ext i
  rcases h.cover i with ⟨j,rfl⟩|⟨k,rfl⟩
  · rw [← mem_pull,← mem_pull,he.1]
  rw [← mem_pull,← mem_pull,he.2]

include h in
theorem value_bound : C.value ≤ A.value * B.value := by
  have : Nonempty ι := ⟨h.p⟩
  have : Nonempty κ := ⟨h.a⟩
  have : Nonempty η := ⟨h.b⟩
  rw [C.root h.p,A.root h.a,B.root h.b,sum_mul_sum]
  refine (sum_le_sum fun S _ => h.crossing_bound S).trans ?_
  let f := fun st : Finset κ × Finset η => A.crossing h.a st.1 * B.crossing h.b st.2
  have hn {α : Type} [DecidableEq α] [Fintype α] (D : Clock α) (p : α) (S : Finset α) :
      0 ≤ D.crossing p S := by
    unfold Clock.crossing; split
    · exact le_rfl
    exact mul_nonneg (mul_nonneg (D.past_nn _) (D.nonneg _ _)) (D.future_nn _)
  rw [← Fintype.sum_prod_type f]
  rw [← sum_image (f := f) h.inj.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => mul_nonneg (hn _ _ _) (hn _ _ _))

end Join

end Mott.Kernel
