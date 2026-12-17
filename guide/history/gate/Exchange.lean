import Std
namespace Exchange

-- If adding mass Q at a fixed collection of pairs (weight products
-- summing to K) costs removal T, consider a shift of t from T to Q.
-- The gain after division by 6 is >= K*(Q-T+2*t) - t*t.
theorem expansion (K Q T : Int)
    (hk : 0 < K) (hq : 0 < Q) (ht : 0 < T)
    (ho : ∀ t : Int, 0 < t → t ≤ T → K*(Q-T+2*t) < t*t) :
    Q+K < T := by
  rcases Int.le_total T K with h|h
  · have a := ho T ht (Int.le_refl _)
    have b := Int.mul_pos hk hq
    have c := Int.mul_le_mul_of_nonneg_right h (show 0 ≤ T by omega)
    simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
      Int.mul_comm, Int.mul_left_comm, Int.mul_assoc] at *
    simp only [←Int.mul_assoc] at *
    omega
  · have a := ho K (by omega) h
    apply Classical.byContradiction
    intro hh
    have b := Int.mul_nonneg (show 0 ≤ K by omega) (show 0 ≤ Q+K-T by omega)
    simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
      Int.mul_comm, Int.mul_left_comm, Int.mul_assoc] at *
    simp only [←Int.mul_assoc] at *
    omega

-- Pointwise lower bound on H(y,z-z',z-z') for probability laws.
theorem curvature (a b c m : Int) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hb : b ≤ m) : -2*m ≤ a-2*b+c := by omega

#print axioms expansion
#print axioms curvature
end Exchange
