module
public import ExternalTarget
import all CircleMidsets
@[expose] public section
set_option autoImplicit false
universe u
namespace ExternalReview

theorem certified : Goal.{u} := by
  intro X metric compact two pairs
  exact CircleMidsets.unconditional pairs

#print Goal
#print certified
#print axioms certified
end ExternalReview

namespace ExternalReview

theorem kline_certified : KlineGoal.{u} := by
  intro X metric compact con lc many pairs sep
  exact CircleMidsets.bing compact con lc many sep pairs

#print KlineGoal
#print kline_certified
#print axioms kline_certified
end ExternalReview


namespace ExternalReview

theorem via_bing : Goal.{u} := by
  intro X metric compact many pairs
  exact CircleMidsets.Cech.sphere_of_bing CircleMidsets.bing compact many pairs

#print via_bing
#print axioms via_bing
end ExternalReview

