import CubicLocalFourth
import CubicAggregate

namespace Chan.Cubic

theorem local_fourth_of_radical (hr : RadicalFourth) : LocalFourth :=
  local_fourth_of_aggregate (radical_aggregate hr)

end Chan.Cubic
