import Certificate
noncomputable section
namespace Tide
namespace Packet
/-- Triples ordered by last vertex, then first vertex, then second vertex. -/
def positions (n : ℕ) : List (Fin n × Fin n × Fin n) :=
  (List.finRange n).flatMap fun k =>
    (List.finRange n).flatMap fun i =>
      (List.finRange n).filterMap fun j =>
        if i < j ∧ j < k then some (i,j,k) else none

def mask {n : ℕ} (G : Kernel (Fin n)) : ℕ :=
  (positions n).foldr (fun t acc => (bit (G t.1 t.2.1 t.2.2)).toNat + 2*acc) 0
end Packet
end Tide
