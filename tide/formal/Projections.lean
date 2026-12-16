import Cut
import Packet
import Piece
namespace Tide
noncomputable section
open Fast Packet

theorem cut_xyz (m : ℕ) : Slice.read xyz m = mask (sample (decodeMask m) ![4,5,6]) := by
  let a : Vector (Fin 7) 3 := #v[4,5,6]
  have e : (fun i : Fin 3 => a[i.val]) = ![4,5,6] := by funext i; fin_cases i <;> rfl
  change cut (fun i : Fin 3 => a[i.val]) m = _
  rw [e, cut_eq]

theorem cut_p0 (m : ℕ) : Slice.read p0 m = mask (sample (decodeMask m) ![1,2,3]) := by
  let a : Vector (Fin 7) 3 := #v[1,2,3]
  have e : (fun i : Fin 3 => a[i.val]) = ![1,2,3] := by funext i; fin_cases i <;> rfl
  change cut (fun i : Fin 3 => a[i.val]) m = _
  rw [e, cut_eq]

theorem cut_p1 (m : ℕ) : Slice.read p1 m = mask (sample (decodeMask m) ![1,2,3,4]) := by
  let a : Vector (Fin 7) 4 := #v[1,2,3,4]
  have e : (fun i : Fin 4 => a[i.val]) = ![1,2,3,4] := by funext i; fin_cases i <;> rfl
  change cut (fun i : Fin 4 => a[i.val]) m = _
  rw [e, cut_eq]

theorem cut_p2 (m : ℕ) : Slice.read p2 m = mask (sample (decodeMask m) ![1,2,5,6]) := by
  let a : Vector (Fin 7) 4 := #v[1,2,5,6]
  have e : (fun i : Fin 4 => a[i.val]) = ![1,2,5,6] := by funext i; fin_cases i <;> rfl
  change cut (fun i : Fin 4 => a[i.val]) m = _
  rw [e, cut_eq]

theorem cut_p3 (m : ℕ) : Slice.read p3 m = mask (sample (decodeMask m) ![1,2,3,4,5]) := by
  let a : Vector (Fin 7) 5 := #v[1,2,3,4,5]
  have e : (fun i : Fin 5 => a[i.val]) = ![1,2,3,4,5] := by funext i; fin_cases i <;> rfl
  change cut (fun i : Fin 5 => a[i.val]) m = _
  rw [e, cut_eq]

theorem cut_p4 (m : ℕ) : Slice.read p4 m = mask (sample (decodeMask m) ![1,2,3,4,6]) := by
  let a : Vector (Fin 7) 5 := #v[1,2,3,4,6]
  have e : (fun i : Fin 5 => a[i.val]) = ![1,2,3,4,6] := by funext i; fin_cases i <;> rfl
  change cut (fun i : Fin 5 => a[i.val]) m = _
  rw [e, cut_eq]

theorem cut_p5 (m : ℕ) : Slice.read p5 m = mask (sample (decodeMask m) ![0,1,2,3]) := by
  let a : Vector (Fin 7) 4 := #v[0,1,2,3]
  have e : (fun i : Fin 4 => a[i.val]) = ![0,1,2,3] := by funext i; fin_cases i <;> rfl
  change cut (fun i : Fin 4 => a[i.val]) m = _
  rw [e, cut_eq]

theorem cut_p6 (m : ℕ) : Slice.read p6 m = mask (sample (decodeMask m) ![0,4,5,6]) := by
  let a : Vector (Fin 7) 4 := #v[0,4,5,6]
  have e : (fun i : Fin 4 => a[i.val]) = ![0,4,5,6] := by funext i; fin_cases i <;> rfl
  change cut (fun i : Fin 4 => a[i.val]) m = _
  rw [e, cut_eq]

theorem cut_p7 (m : ℕ) : Slice.read p7 m = mask (sample (decodeMask m) ![0,1,2,3,4]) := by
  let a : Vector (Fin 7) 5 := #v[0,1,2,3,4]
  have e : (fun i : Fin 5 => a[i.val]) = ![0,1,2,3,4] := by funext i; fin_cases i <;> rfl
  change cut (fun i : Fin 5 => a[i.val]) m = _
  rw [e, cut_eq]

theorem cut_p8 (m : ℕ) : Slice.read p8 m = mask (sample (decodeMask m) ![0,1,2,5,6]) := by
  let a : Vector (Fin 7) 5 := #v[0,1,2,5,6]
  have e : (fun i : Fin 5 => a[i.val]) = ![0,1,2,5,6] := by funext i; fin_cases i <;> rfl
  change cut (fun i : Fin 5 => a[i.val]) m = _
  rw [e, cut_eq]

theorem cut_p9 (m : ℕ) : Slice.read p9 m = mask (sample (decodeMask m) ![0,1,2,3,4,5]) := by
  let a : Vector (Fin 7) 6 := #v[0,1,2,3,4,5]
  have e : (fun i : Fin 6 => a[i.val]) = ![0,1,2,3,4,5] := by funext i; fin_cases i <;> rfl
  change cut (fun i : Fin 6 => a[i.val]) m = _
  rw [e, cut_eq]

theorem cut_p10 (m : ℕ) : Slice.read p10 m = mask (sample (decodeMask m) ![0,1,2,3,4,6]) := by
  let a : Vector (Fin 7) 6 := #v[0,1,2,3,4,6]
  have e : (fun i : Fin 6 => a[i.val]) = ![0,1,2,3,4,6] := by funext i; fin_cases i <;> rfl
  change cut (fun i : Fin 6 => a[i.val]) m = _
  rw [e, cut_eq]

theorem cut_p11 (m : ℕ) : Slice.read p11 m = mask (sample (decodeMask m) ![0,1,2,3,5]) := by
  let a : Vector (Fin 7) 5 := #v[0,1,2,3,5]
  have e : (fun i : Fin 5 => a[i.val]) = ![0,1,2,3,5] := by funext i; fin_cases i <;> rfl
  change cut (fun i : Fin 5 => a[i.val]) m = _
  rw [e, cut_eq]

theorem cut_p12 (m : ℕ) : Slice.read p12 m = mask (sample (decodeMask m) ![0,1,2,3,6]) := by
  let a : Vector (Fin 7) 5 := #v[0,1,2,3,6]
  have e : (fun i : Fin 5 => a[i.val]) = ![0,1,2,3,6] := by funext i; fin_cases i <;> rfl
  change cut (fun i : Fin 5 => a[i.val]) m = _
  rw [e, cut_eq]

theorem cut_p13 (m : ℕ) : Slice.read p13 m = mask (sample (decodeMask m) ![4,0,1,2]) := by
  let a : Vector (Fin 7) 4 := #v[4,0,1,2]
  have e : (fun i : Fin 4 => a[i.val]) = ![4,0,1,2] := by funext i; fin_cases i <;> rfl
  change cut (fun i : Fin 4 => a[i.val]) m = _
  rw [e, cut_eq]

theorem cut_p14 (m : ℕ) : Slice.read p14 m = mask (sample (decodeMask m) ![4,0,1,2,3]) := by
  let a : Vector (Fin 7) 5 := #v[4,0,1,2,3]
  have e : (fun i : Fin 5 => a[i.val]) = ![4,0,1,2,3] := by funext i; fin_cases i <;> rfl
  change cut (fun i : Fin 5 => a[i.val]) m = _
  rw [e, cut_eq]

theorem ext_0 (G : Seven) : extension G 0 = sample G ![0,1,2,3,4] := by
  unfold extension
  apply congrArg (@sample (Fin 7) (Fin 5) G)
  funext i
  fin_cases i <;> rfl

theorem ext_1 (G : Seven) : extension G 1 = sample G ![0,1,2,3,5] := by
  unfold extension
  apply congrArg (@sample (Fin 7) (Fin 5) G)
  funext i
  fin_cases i <;> rfl

theorem ext_2 (G : Seven) : extension G 2 = sample G ![0,1,2,3,6] := by
  unfold extension
  apply congrArg (@sample (Fin 7) (Fin 5) G)
  funext i
  fin_cases i <;> rfl

theorem roots_mask (G : Seven) : roots G = sample G ![0,1,2,3] := by
  unfold roots
  apply congrArg (@sample (Fin 7) (Fin 4) G)
  funext i
  fin_cases i <;> rfl

theorem xyz_face (G : Seven) : (mask (sample G ![4,5,6]):ℤ) = finalFace G := by
  have h : positions 3 = [(0,1,2)] := by decide
  simp only [mask,h,List.foldr_cons,List.foldr_nil,mul_zero,add_zero]
  change Int.ofNat (finalFace G).toNat = finalFace G
  simp [finalFace,bit]
  split <;> simp

theorem reAlpha (G : Seven) : sample (extension G 0) ![4,0,1,2] = sample G ![4,0,1,2] := by
  rw [ext_0,sample_comp]
  apply congrArg (@sample (Fin 7) (Fin 4) G)
  funext i
  fin_cases i <;> rfl

theorem reBeta (G : Seven) : sample (extension G 0) ![4,0,1,2,3] = sample G ![4,0,1,2,3] := by
  rw [ext_0,sample_comp]
  apply congrArg (@sample (Fin 7) (Fin 5) G)
  funext i
  fin_cases i <;> rfl
end
end Tide
