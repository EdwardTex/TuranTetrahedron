import Std
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
namespace Seven
-- Arc order: ab ac ba bc ca cb. Each vertex sends at most one arc,
-- and all three vertices are incident with at least one arc.
def hit (ab ac ba bc ca cb : Bool) : Bool :=
  !(ab && ac) && !(ba && bc) && !(ca && cb) &&
  (ab || ac || ba || ca) && (ba || bc || ab || cb) && (ca || cb || ac || bc)
def member (i j k : Nat) : Bool :=
  match i,j,k with
  | 0, 1, 2 => true
  | 0, 1, 3 => true
  | 0, 2, 3 => true
  | 0, 2, 4 => true
  | 0, 2, 6 => true
  | 0, 3, 4 => true
  | 0, 3, 5 => true
  | 1, 2, 4 => true
  | 1, 2, 5 => true
  | 1, 2, 6 => true
  | 1, 3, 4 => true
  | 1, 3, 5 => true
  | 1, 4, 5 => true
  | 1, 5, 6 => true
  | 2, 3, 5 => true
  | 2, 3, 6 => true
  | 3, 5, 6 => true
  | _, _, _ => false
theorem noK4 : ∀ a b c d : Fin 7, a < b → b < c → c < d →
    ¬ (member a b c ∧ member a b d ∧ member a c d ∧ member b c d) := by
  decide +kernel
theorem obstruction
    (x01 x02 x03 x04 x05 x06 : Bool)
    (x10 x12 x13 x14 x15 x16 : Bool)
    (x20 x21 x23 x24 x25 x26 : Bool)
    (x30 x31 x32 x34 x35 x36 : Bool)
    (x40 x41 x42 x43 x45 x46 : Bool)
    (x50 x51 x52 x53 x54 x56 : Bool)
    (x60 x61 x62 x63 x64 x65 : Bool)
    (d01 : ¬ (x01 ∧ x10))
    (d02 : ¬ (x02 ∧ x20))
    (d03 : ¬ (x03 ∧ x30))
    (d04 : ¬ (x04 ∧ x40))
    (d05 : ¬ (x05 ∧ x50))
    (d06 : ¬ (x06 ∧ x60))
    (d12 : ¬ (x12 ∧ x21))
    (d13 : ¬ (x13 ∧ x31))
    (d14 : ¬ (x14 ∧ x41))
    (d15 : ¬ (x15 ∧ x51))
    (d16 : ¬ (x16 ∧ x61))
    (d23 : ¬ (x23 ∧ x32))
    (d24 : ¬ (x24 ∧ x42))
    (d25 : ¬ (x25 ∧ x52))
    (d26 : ¬ (x26 ∧ x62))
    (d34 : ¬ (x34 ∧ x43))
    (d35 : ¬ (x35 ∧ x53))
    (d36 : ¬ (x36 ∧ x63))
    (d45 : ¬ (x45 ∧ x54))
    (d46 : ¬ (x46 ∧ x64))
    (d56 : ¬ (x56 ∧ x65))
    (h012 : hit x01 x02 x10 x12 x20 x21)
    (h013 : hit x01 x03 x10 x13 x30 x31)
    (h023 : hit x02 x03 x20 x23 x30 x32)
    (h024 : hit x02 x04 x20 x24 x40 x42)
    (h026 : hit x02 x06 x20 x26 x60 x62)
    (h034 : hit x03 x04 x30 x34 x40 x43)
    (h035 : hit x03 x05 x30 x35 x50 x53)
    (h124 : hit x12 x14 x21 x24 x41 x42)
    (h125 : hit x12 x15 x21 x25 x51 x52)
    (h126 : hit x12 x16 x21 x26 x61 x62)
    (h134 : hit x13 x14 x31 x34 x41 x43)
    (h135 : hit x13 x15 x31 x35 x51 x53)
    (h145 : hit x14 x15 x41 x45 x51 x54)
    (h156 : hit x15 x16 x51 x56 x61 x65)
    (h235 : hit x23 x25 x32 x35 x52 x53)
    (h236 : hit x23 x26 x32 x36 x62 x63)
    (h356 : hit x35 x36 x53 x56 x63 x65)
    : False := by
  unfold hit at *
  grind (splits := 1000)
#print axioms noK4
#print axioms obstruction
end Seven
