module
public import Foundation.FirstOrder.Syntax.Classical.Operator

public section

namespace OwnershipFixtures
def localApi := 1
end OwnershipFixtures

namespace FFL
def foreignDeclaration := 0
export OwnershipFixtures (localApi)
-- A generated-looking suffix also needs a genuine dependency-owned parent.
theorem Fabricated.eq_1 : True := True.intro
-- Using a genuine dependency parent also does not grant ownership.
theorem FirstOrder.Semiterm.fn.extraLaw : True := True.intro
end FFL
