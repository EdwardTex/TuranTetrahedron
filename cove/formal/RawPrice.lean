import Data
import Packed

namespace ExactPrice
noncomputable section
set_option maxHeartbeats 0

def slack := 2728518867404096566604119 * (packedLow + ones 1295600) -
  142705226417770881 * (packedGap + ones 1295600)

theorem lowFits : fits 1295600 (2^128) packedLow := by
  unfold fits
  decide +kernel

theorem gapFits : fits 1295600 (2^128) packedGap := by
  unfold fits
  decide +kernel

theorem slackFits : fits 1295600 (2^255) slack := by
  unfold fits
  decide +kernel

theorem exactSlack :
    2728518867404096566604119 * (packedLow + ones 1295600) =
      142705226417770881 * (packedGap + ones 1295600) + slack := by
  decide +kernel

theorem packedAccepted (i : Fin 1295600) :
    142705226417770881 * (lane packedGap i.val + 1) ≤
    2728518867404096566604119 * (lane packedLow i.val + 1) :=
  lanes (by decide) (by decide) lowFits gapFits slackFits exactSlack i.val i.isLt

#print axioms packedAccepted

end
end ExactPrice
