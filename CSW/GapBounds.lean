import CSW.Growth

/-! # High-host bound on the normalized adjacent gap -/

namespace CSW.Growth

private theorem high_host_coefficient (j n : Nat) (hj : 1 ≤ j) (hlarge : 2*j*j ≤ n) :
    2*n*n*(n+1) ≤ (2*n-1)*((n+1-j)*(n+j+1)) := by
  let k := 2*n-1
  let d := n+1-j
  let K := d*(n+j+1)
  have hjj := Nat.le_mul_of_pos_right j hj
  have hsquare : 2*j*j = 2*(j*j) := by ac_rfl
  have hnj : j ≤ n := by omega
  have hk : k+1 = 2*n := by dsimp [k]; omega
  have hd : d+j = n+1 := by dsimp [d]; omega
  have hK : K+j*j = (n+1)*(n+1) := by
    change d*(n+j+1)+j*j = (n+1)*(n+1)
    rw [show n+j+1 = (d+j)+j by omega, ← hd]
    simp only [Nat.mul_add, Nat.add_mul]
    ac_rfl
  have identity : k*K + (2*n)*(j*j) + 1 = 2*n*n*(n+1) + n*n + j*j := by
    apply Nat.add_right_cancel (m := (n+1)*(n+1))
    calc
      (k*K + (2*n)*(j*j) + 1) + ((n+1)*(n+1)) = (k+1)*(K+j*j) + j*j + 1 := by
        rw [← hk, ← hK]
        simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul]
        ac_rfl
      _ = (2*n)*((n+1)*(n+1)) + j*j + 1 := by rw [hk, hK]
      _ = (2*n*n*(n+1) + n*n + j*j) + ((n+1)*(n+1)) := by
        simp only [Nat.two_mul, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
        ac_rfl
  have hsq : (2*n)*(j*j) ≤ n*n := by
    simpa only [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm] using Nat.mul_le_mul_left n hlarge
  change 2*n*n*(n+1) ≤ k*K
  omega

/-- Deletion at pattern size `j` and lower growth at `j+1` give the
large-host half gap. This is valid for every `j ≥ 1` and `n ≥ 2*j²`. -/
theorem high_host_half_gap (F : Nat → Nat → Nat) (j n : Nat) (hj : 1 ≤ j)
    (hlarge : 2*j*j ≤ n)
    (hpos : 0 < F j n * F (j+1) (n+1))
    (upper : (n+1-j)*F j (n+1) ≤ (n+1)*F j n)
    (lower : (n+(j+1))*F (j+1) n ≤ n*F (j+1) (n+1)) :
    Rate.le half (gap F j n) := by
  let W := F j n * F (j+1) (n+1)
  let X := F (j+1) n * F j (n+1)
  let K := (n+1-j)*(n+j+1)
  let k := 2*n-1
  have hjj := Nat.le_mul_of_pos_right j hj
  have hsquare : 2*j*j = 2*(j*j) := by ac_rfl
  have hnj : j ≤ n := by omega
  have hK : 0 < K := Nat.mul_pos (by omega) (by omega)
  have hk : k+1 = 2*n := by dsimp [k]; omega
  have hg : K*X ≤ (n*(n+1))*W := by
    simpa only [K, X, W, Nat.add_assoc, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
      Nat.mul_le_mul upper lower
  have hn := high_host_coefficient j n hj hlarge
  change 2*n*n*(n+1) ≤ k*K at hn
  have hsubs : (2*n)*X ≤ k*W := by
    apply Nat.le_of_mul_le_mul_left (c := K) _ hK
    calc
      K*((2*n)*X) = (2*n)*(K*X) := by ac_rfl
      _ ≤ (2*n)*((n*(n+1))*W) := Nat.mul_le_mul_left _ hg
      _ = (2*n*n*(n+1))*W := by ac_rfl
      _ ≤ (k*K)*W := Nat.mul_le_mul_right _ hn
      _ = K*(k*W) := by ac_rfl
  have heq : k*W+W = (2*n)*W := by rw [← hk, Nat.add_mul, Nat.one_mul]
  change 1 * max W 1 ≤ (n*(W-X))*2
  rw [Nat.max_eq_left hpos, Nat.one_mul, show (n*(W-X))*2 = (2*n)*(W-X) by ac_rfl,
    Nat.mul_sub]
  omega

/-- Across a balanced root, the crossing-only adjacent gap preserves the
entire child gap. The factorization proves both host and pattern parities
without forming any growth ratio with a potentially zero denominator. -/
theorem crossing_gap (F : Nat → Nat → Nat) (j n : Nat) (hj : 8 ≤ j) (hn : 2*j-2 ≤ n)
    (support : ∀ s t, 0 < s → s ≤ t → 0 < F s t)
    (child : 0 < (gap F (j/2) (n/2)).num) :
    Rate.le (gap F (j/2) (n/2)) (gap (Minors.crossing F) j n) := by
  let p := j/2
  let m := n/2
  let A := F p m * F (p+1) (m+1)
  let B := F (p+1) m * F p (m+1)
  let T := F ((j+1)/2) ((n+1)/2)
  let U := Minors.crossing F j n * Minors.crossing F (j+1) (n+1)
  let V := Minors.crossing F (j+1) n * Minors.crossing F j (n+1)
  have h := positive_adjacent_of_gap F p m child
  have hchild : B < A := h
  have hcross : V < U := Minors.crossing_adjacent_positive F j n (by omega) (by omega) support h
  have hid : U + (T*T)*B = V + (T*T)*A := Minors.crossing_factor F j n
  have hdiff : U-V = (T*T)*(A-B) := by rw [Nat.mul_sub]; omega
  have hub : U ≤ 2*(T*T)*A := Minors.crossing_product_bound F j n (Nat.le_of_lt hchild)
  change (m*(A-B))*(max U 1) ≤ (n*(U-V))*(max A 1)
  rw [Nat.max_eq_left (by omega : 1 ≤ U), Nat.max_eq_left (by omega : 1 ≤ A), hdiff]
  calc
    (m*(A-B))*U ≤ (m*(A-B))*(2*(T*T)*A) := Nat.mul_le_mul_left _ hub
    _ = ((2*m)*((T*T)*(A-B)))*A := by ac_rfl
    _ ≤ (n*((T*T)*(A-B)))*A := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by dsimp [m]; omega))

#print axioms crossing_gap
#print axioms high_host_half_gap

end CSW.Growth
