import H612.Sieve3_0
import H612.Sieve3_1
import H612.Sieve3_2
import H612.Sieve3_3


namespace JacobsthalH612
open JacobsthalFormal

theorem upper_4_17199 : Upper (oddPrimorial 4) 17199 7864 :=
  upper_base 17199 40 wheel_upper_84

theorem upper_5_17199 : Upper (oddPrimorial 5) 17199 7151 :=
  upper_step 4 11 17199 7864 713
    (by decide) prime_4 upper_4_17199 lower_4_1563

end JacobsthalH612
