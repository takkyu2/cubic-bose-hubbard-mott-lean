module

public import Mott.Ground

/-! Color rotation on individually labeled bosons without any local occupation cutoff. -/

@[expose] public section
noncomputable section

open Classical Matrix Finset Filter Topology

namespace Mott.Rep

variable {ι : Type} [DecidableEq ι]

def z (s : Finset ι) (i : ι) : ℝ := if i ∈ s then -1 else 1

def parity (s : Finset ι) : ℝ := (-1)^s.card

def phase (s : Finset ι) : ℝ := (-1)^(s.card/2)

def flip (i : ι) (s : Finset ι) : Finset ι := if i ∈ s then s.erase i else insert i s

@[simp] theorem mem_flip (i j : ι) (s : Finset ι) :
    j ∈ flip i s ↔ if j = i then j ∉ s else j ∈ s := by
  by_cases hj : j = i <;> by_cases hi : i ∈ s <;> simp [flip,hj,hi]

@[simp] theorem flip_flip (i : ι) (s : Finset ι) : flip i (flip i s) = s := by
  ext k
  by_cases hk : k = i <;> simp [hk]

theorem flip_comm (i j : ι) (s : Finset ι) : flip i (flip j s) = flip j (flip i s) := by
  ext k
  simp only [mem_flip]
  split_ifs <;> simp

def toggle (i : ι) : Equiv.Perm (Finset ι) where
  toFun := flip i
  invFun := flip i
  left_inv := flip_flip i
  right_inv := flip_flip i

def both (i j : ι) (s : Finset ι) := flip j (flip i s)

theorem both_both (i j : ι) (s : Finset ι) : both i j (both i j s) = s := by
  rw [both,both,flip_comm i j,flip_flip,flip_flip]

def togglePair (i j : ι) : Equiv.Perm (Finset ι) := (toggle i).trans (toggle j)

@[simp] theorem z_mul (s : Finset ι) (i : ι) : z s i * z s i = 1 := by
  unfold z; split <;> norm_num

@[simp] theorem z_sq (s : Finset ι) (i : ι) : z s i ^ 2 = 1 := by rw [sq,z_mul]

theorem z_flip_self (s : Finset ι) (i : ι) : z (flip i s) i = -z s i := by
  by_cases h : i ∈ s <;> simp [z,h]

theorem z_flip_ne (s : Finset ι) {i j : ι} (h : j ≠ i) : z (flip i s) j = z s j := by
  simp [z,h]

theorem z_ne_iff (s : Finset ι) (i j : ι) :
    z s i ≠ z s j ↔ (i ∈ s ∧ j ∉ s) ∨ (i ∉ s ∧ j ∈ s) := by
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> norm_num [z,hi,hj]

theorem both_card {i j : ι} {s : Finset ι} (h : z s i ≠ z s j) :
    (both i j s).card = s.card := by
  have hne : j ≠ i := by rintro rfl; exact h rfl
  rcases (z_ne_iff _ _ _).mp h with ⟨hi,hj⟩|⟨hi,hj⟩
  · have he : j ∉ s.erase i := fun hh => hj (mem_erase.mp hh).2
    simp only [both,flip,ite_eq_left hi,ite_eq_right he,card_insert_of_notMem he,
      card_erase_of_mem hi]
    exact Nat.sub_add_cancel (card_pos.mpr ⟨_,hi⟩)
  · have he : j ∈ insert i s := mem_insert_of_mem hj
    simp only [both,flip,ite_eq_right hi,ite_eq_left he,card_erase_of_mem he,
      card_insert_of_notMem hi,Nat.add_sub_cancel]

theorem parity_insert {s : Finset ι} {i : ι} (h : i ∉ s) :
    parity (insert i s) = -parity s := by
  simp [parity,card_insert_of_notMem h,pow_succ]

theorem parity_flip (i : ι) (s : Finset ι) : parity (flip i s) = -parity s := by
  by_cases h : i ∈ s
  · have h1 := parity_insert (notMem_erase i s)
    rw [insert_erase h] at h1
    rw [flip,ite_eq_left h,h1,neg_neg]
  rw [flip,ite_eq_right h,parity_insert h]

theorem parity_both (i j : ι) (s : Finset ι) : parity (both i j s) = parity s := by
  rw [both,parity_flip,parity_flip,neg_neg]

theorem sign_sq (n : ℕ) : ((-1:ℝ)^n)^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul]; norm_num

omit [DecidableEq ι] in
@[simp] theorem parity_sq (s : Finset ι) : parity s ^ 2 = 1 := sign_sq _
omit [DecidableEq ι] in
@[simp] theorem phase_sq (s : Finset ι) : phase s ^ 2 = 1 := sign_sq _

theorem sign_step (n : ℕ) :
    (-1:ℝ)^((n+1)/2) = (-1)^n * (-1)^(n/2) := by
  rcases Nat.even_or_odd n with ⟨k,rfl⟩|⟨k,rfl⟩
  · rw [show (k+k+1)/2 = k by omega,show (k+k)/2 = k by omega,pow_add,← sq,sign_sq,one_mul]
  rw [show (2*k+1+1)/2 = k+1 by omega,show (2*k+1)/2 = k by omega,
    pow_succ,pow_succ,pow_mul]
  norm_num

theorem phase_flip (i : ι) (s : Finset ι) :
    phase (flip i s) = parity s * z s i * phase s := by
  by_cases hi : i ∈ s
  · have h : phase s = parity (s.erase i)*phase (s.erase i) := by
      unfold phase parity
      have h1 := sign_step (s.erase i).card
      rwa [show (s.erase i).card+1 = s.card from card_erase_add_one hi] at h1
    have hh := parity_flip i s
    rw [flip,ite_eq_left hi] at hh
    rw [flip,ite_eq_left hi,h,hh,z,ite_eq_left hi]
    linear_combination -(phase (s.erase i))*parity_sq s
  simp only [flip,ite_eq_right hi,z,phase,parity,card_insert_of_notMem hi,mul_one]
  exact sign_step _

/-- Unnormalized real Hadamard transform followed by a common phase on each parity. -/
def chi (s t : Finset ι) : ℝ := ∏ i ∈ s, z t i
def U (s t : Finset ι) := phase s * chi s t

theorem chi_symm (s t : Finset ι) : chi s t = chi t s := by
  have he (a b : Finset ι) : chi a b = (-1)^((a ∩ b).card) := by
    simp only [chi,z,← prod_filter,filter_mem_eq_inter,prod_const]
  rw [he,he,inter_comm]

theorem chi_flip (i : ι) (s t : Finset ι) :
    chi (flip i s) t = z t i * chi s t := by
  unfold chi flip
  by_cases hi : i ∈ s
  · rw [ite_eq_left hi,← mul_prod_erase s (z t) hi,← mul_assoc,z_mul,one_mul]
  rw [ite_eq_right hi,prod_insert hi]

@[simp] theorem chi_sq (s t : Finset ι) : chi s t ^ 2 = 1 := by
  rw [chi,← prod_pow]
  simp

@[simp] theorem U_sq (s t : Finset ι) : U s t ^ 2 = 1 := by rw [U,mul_pow,chi_sq,phase_sq,mul_one]

theorem U_left (i : ι) (s t : Finset ι) :
    U (flip i s) t = parity s * z s i * z t i * U s t := by
  rw [U,U,phase_flip,chi_flip]
  ring

theorem U_right (i : ι) (s t : Finset ι) : U s (flip i t) = z s i * U s t := by
  rw [U,U,chi_symm s (flip i t),chi_flip,chi_symm t s]
  ring

theorem U_both_left {i j : ι} (h : i ≠ j) (s t : Finset ι) :
    U (both i j s) t = -(z s i * z s j) * (z t i * z t j) * U s t := by
  rw [both,U_left,U_left,z_flip_ne _ h.symm,parity_flip]
  linear_combination -z s i * z s j * z t i * z t j * U s t * parity_sq s

theorem U_both_right (i j : ι) (s t : Finset ι) :
    U s (both i j t) = z s i * z s j * U s t := by
  rw [both,U_right,U_right]; ring

variable [Fintype ι]

theorem U_compl (s t : Finset ι) : U s tᶜ = parity s * U s t := by
  have hc (i : ι) : z tᶜ i = (-1)*z t i := by
    by_cases hi : i ∈ t <;> simp [hi,z]
  simp only [U,chi,hc,prod_mul_distrib,prod_const,parity]
  ring

theorem z_total (s : Finset ι) :
    ∑ i, z s i = (Fintype.card ι : ℝ) - 2*s.card := by
  rw [← sum_add_sum_compl s]
  have ha : ∑ i ∈ s, z s i = ∑ _ ∈ s, (-1:ℝ) := sum_congr rfl fun i hi => by simp [z,hi]
  have hb : ∑ i ∈ sᶜ, z s i = ∑ _ ∈ sᶜ, (1:ℝ) :=
    sum_congr rfl fun i hi => by simp [z,mem_compl.mp hi]
  rw [ha,hb,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_compl,Nat.cast_sub (card_le_univ s)]
  ring

end Mott.Rep
