import Kagome.Heisenberg.Scan
import Kagome.Heisenberg.Vector

/-! Each binary suffix on a theorem name records the prefix decisions.
At a fork the high child comes first in the signed data. Checking the
branches separately bounds the peak memory of the reductions. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 16384
namespace Kagome.Isotropic
open Kagome.Local29

theorem chunk0000000000000 :
    Chunk (child false (child false (child false (child false (child false (child false (child false (child false (child false (child false (child false (child false (child false stateTree))))))))))))) 16 0 4368 21182223 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem chunk0000000000001 :
    Chunk (child true (child false (child false (child false (child false (child false (child false (child false (child false (child false (child false (child false (child false stateTree))))))))))))) 16 1 1820 4156595 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem chunk000000000000 :
    Chunk (child false (child false (child false (child false (child false (child false (child false (child false (child false (child false (child false (child false stateTree)))))))))))) 17 0 6188 25338818 :=
  join (child false (child false (child false (child false (child false (child false (child false (child false (child false (child false (child false (child false stateTree)))))))))))) (n:=16) (k:=0) (by decide +kernel) chunk0000000000000 chunk0000000000001

theorem chunk000000000001 :
    Chunk (child true (child false (child false (child false (child false (child false (child false (child false (child false (child false (child false (child false stateTree)))))))))))) 17 1 2380 48620746 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem chunk00000000000 :
    Chunk (child false (child false (child false (child false (child false (child false (child false (child false (child false (child false (child false stateTree))))))))))) 18 0 8568 73959564 :=
  join (child false (child false (child false (child false (child false (child false (child false (child false (child false (child false (child false stateTree))))))))))) (n:=17) (k:=0) (by decide +kernel) chunk000000000000 chunk000000000001

theorem chunk00000000001 :
    Chunk (child true (child false (child false (child false (child false (child false (child false (child false (child false (child false (child false stateTree))))))))))) 18 1 3060 18551702 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem chunk0000000000 :
    Chunk (child false (child false (child false (child false (child false (child false (child false (child false (child false (child false stateTree)))))))))) 19 0 11628 92511266 :=
  join (child false (child false (child false (child false (child false (child false (child false (child false (child false (child false stateTree)))))))))) (n:=18) (k:=0) (by decide +kernel) chunk00000000000 chunk00000000001

theorem chunk0000000001 :
    Chunk (child true (child false (child false (child false (child false (child false (child false (child false (child false (child false stateTree)))))))))) 19 1 3876 12191061 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem chunk000000000 :
    Chunk (child false (child false (child false (child false (child false (child false (child false (child false (child false stateTree))))))))) 20 0 15504 104702327 :=
  join (child false (child false (child false (child false (child false (child false (child false (child false (child false stateTree))))))))) (n:=19) (k:=0) (by decide +kernel) chunk0000000000 chunk0000000001

theorem chunk000000001 :
    Chunk (child true (child false (child false (child false (child false (child false (child false (child false (child false stateTree))))))))) 20 1 4845 55108013 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem chunk00000000 :
    Chunk (child false (child false (child false (child false (child false (child false (child false (child false stateTree)))))))) 21 0 20349 159810340 :=
  join (child false (child false (child false (child false (child false (child false (child false (child false stateTree)))))))) (n:=20) (k:=0) (by decide +kernel) chunk000000000 chunk000000001

theorem chunk000000010 :
    Chunk (child false (child true (child false (child false (child false (child false (child false (child false (child false stateTree))))))))) 20 1 4845 115766468 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem chunk000000011 :
    Chunk (child true (child true (child false (child false (child false (child false (child false (child false (child false stateTree))))))))) 20 2 1140 747519 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem chunk00000001 :
    Chunk (child true (child false (child false (child false (child false (child false (child false (child false stateTree)))))))) 21 1 5985 116513987 :=
  join (child true (child false (child false (child false (child false (child false (child false (child false stateTree)))))))) (n:=20) (k:=1) (by decide +kernel) chunk000000010 chunk000000011

theorem chunk0000000 :
    Chunk (child false (child false (child false (child false (child false (child false (child false stateTree))))))) 22 0 26334 276324327 :=
  join (child false (child false (child false (child false (child false (child false (child false stateTree))))))) (n:=21) (k:=0) (by decide +kernel) chunk00000000 chunk00000001

theorem chunk000000100 :
    Chunk (child false (child false (child true (child false (child false (child false (child false (child false (child false stateTree))))))))) 20 1 4845 103159619 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem chunk000000101 :
    Chunk (child true (child false (child true (child false (child false (child false (child false (child false (child false stateTree))))))))) 20 2 1140 2309193 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem chunk00000010 :
    Chunk (child false (child true (child false (child false (child false (child false (child false (child false stateTree)))))))) 21 1 5985 105468812 :=
  join (child false (child true (child false (child false (child false (child false (child false (child false stateTree)))))))) (n:=20) (k:=1) (by decide +kernel) chunk000000100 chunk000000101

theorem chunk00000011 :
    Chunk (child true (child true (child false (child false (child false (child false (child false (child false stateTree)))))))) 21 2 1330 146689 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem chunk0000001 :
    Chunk (child true (child false (child false (child false (child false (child false (child false stateTree))))))) 22 1 7315 105615501 :=
  join (child true (child false (child false (child false (child false (child false (child false stateTree))))))) (n:=21) (k:=1) (by decide +kernel) chunk00000010 chunk00000011

theorem chunk000000 :
    Chunk (child false (child false (child false (child false (child false (child false stateTree)))))) 23 0 33649 381939828 :=
  join (child false (child false (child false (child false (child false (child false stateTree)))))) (n:=22) (k:=0) (by decide +kernel) chunk0000000 chunk0000001

theorem chunk000001000 :
    Chunk (child false (child false (child false (child true (child false (child false (child false (child false (child false stateTree))))))))) 20 1 4845 2060746437 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem chunk000001001 :
    Chunk (child true (child false (child false (child true (child false (child false (child false (child false (child false stateTree))))))))) 20 2 1140 437347256 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem chunk00000100 :
    Chunk (child false (child false (child true (child false (child false (child false (child false (child false stateTree)))))))) 21 1 5985 2498093693 :=
  join (child false (child false (child true (child false (child false (child false (child false (child false stateTree)))))))) (n:=20) (k:=1) (by decide +kernel) chunk000001000 chunk000001001

theorem chunk00000101 :
    Chunk (child true (child false (child true (child false (child false (child false (child false (child false stateTree)))))))) 21 2 1330 811748258 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem chunk0000010 :
    Chunk (child false (child true (child false (child false (child false (child false (child false stateTree))))))) 22 1 7315 3309841951 :=
  join (child false (child true (child false (child false (child false (child false (child false stateTree))))))) (n:=21) (k:=1) (by decide +kernel) chunk00000100 chunk00000101

theorem chunk0000011 :
    Chunk (child true (child true (child false (child false (child false (child false (child false stateTree))))))) 22 2 1540 1004815180 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem chunk000001 :
    Chunk (child true (child false (child false (child false (child false (child false stateTree)))))) 23 1 8855 4314657131 :=
  join (child true (child false (child false (child false (child false (child false stateTree)))))) (n:=22) (k:=1) (by decide +kernel) chunk0000010 chunk0000011

theorem chunk00000 :
    Chunk (child false (child false (child false (child false (child false stateTree))))) 24 0 42504 4696596959 :=
  join (child false (child false (child false (child false (child false stateTree))))) (n:=23) (k:=0) (by decide +kernel) chunk000000 chunk000001

theorem chunk000010000 :
    Chunk (child false (child false (child false (child false (child true (child false (child false (child false (child false stateTree))))))))) 20 1 4845 2217839786 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem chunk000010001 :
    Chunk (child true (child false (child false (child false (child true (child false (child false (child false (child false stateTree))))))))) 20 2 1140 520186561 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem chunk00001000 :
    Chunk (child false (child false (child false (child true (child false (child false (child false (child false stateTree)))))))) 21 1 5985 2738026347 :=
  join (child false (child false (child false (child true (child false (child false (child false (child false stateTree)))))))) (n:=20) (k:=1) (by decide +kernel) chunk000010000 chunk000010001

theorem chunk00001001 :
    Chunk (child true (child false (child false (child true (child false (child false (child false (child false stateTree)))))))) 21 2 1330 894228452 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem chunk0000100 :
    Chunk (child false (child false (child true (child false (child false (child false (child false stateTree))))))) 22 1 7315 3632254799 :=
  join (child false (child false (child true (child false (child false (child false (child false stateTree))))))) (n:=21) (k:=1) (by decide +kernel) chunk00001000 chunk00001001

theorem chunk0000101 :
    Chunk (child true (child false (child true (child false (child false (child false (child false stateTree))))))) 22 2 1540 1074283462 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem chunk000010 :
    Chunk (child false (child true (child false (child false (child false (child false stateTree)))))) 23 1 8855 4706538261 :=
  join (child false (child true (child false (child false (child false (child false stateTree)))))) (n:=22) (k:=1) (by decide +kernel) chunk0000100 chunk0000101

theorem chunk000011 :
    Chunk (child true (child true (child false (child false (child false (child false stateTree)))))) 23 2 1771 6067907 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem chunk00001 :
    Chunk (child true (child false (child false (child false (child false stateTree))))) 24 1 10626 4712606168 :=
  join (child true (child false (child false (child false (child false stateTree))))) (n:=23) (k:=1) (by decide +kernel) chunk000010 chunk000011

theorem chunk0000 :
    Chunk (child false (child false (child false (child false stateTree)))) 25 0 53130 9409203127 :=
  join (child false (child false (child false (child false stateTree)))) (n:=24) (k:=0) (by decide +kernel) chunk00000 chunk00001

theorem chunk000100000 :
    Chunk (child false (child false (child false (child false (child false (child true (child false (child false (child false stateTree))))))))) 20 1 4845 2021650116 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem chunk000100001 :
    Chunk (child true (child false (child false (child false (child false (child true (child false (child false (child false stateTree))))))))) 20 2 1140 495757479 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem chunk00010000 :
    Chunk (child false (child false (child false (child false (child true (child false (child false (child false stateTree)))))))) 21 1 5985 2517407595 :=
  join (child false (child false (child false (child false (child true (child false (child false (child false stateTree)))))))) (n:=20) (k:=1) (by decide +kernel) chunk000100000 chunk000100001

theorem chunk00010001 :
    Chunk (child true (child false (child false (child false (child true (child false (child false (child false stateTree)))))))) 21 2 1330 819489568 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem chunk0001000 :
    Chunk (child false (child false (child false (child true (child false (child false (child false stateTree))))))) 22 1 7315 3336897163 :=
  join (child false (child false (child false (child true (child false (child false (child false stateTree))))))) (n:=21) (k:=1) (by decide +kernel) chunk00010000 chunk00010001

theorem chunk0001001 :
    Chunk (child true (child false (child false (child true (child false (child false (child false stateTree))))))) 22 2 1540 977410726 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem chunk000100 :
    Chunk (child false (child false (child true (child false (child false (child false stateTree)))))) 23 1 8855 4314307889 :=
  join (child false (child false (child true (child false (child false (child false stateTree)))))) (n:=22) (k:=1) (by decide +kernel) chunk0001000 chunk0001001

theorem chunk000101 :
    Chunk (child true (child false (child true (child false (child false (child false stateTree)))))) 23 2 1771 54380348 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem chunk00010 :
    Chunk (child false (child true (child false (child false (child false stateTree))))) 24 1 10626 4368688237 :=
  join (child false (child true (child false (child false (child false stateTree))))) (n:=23) (k:=1) (by decide +kernel) chunk000100 chunk000101

theorem chunk00011 :
    Chunk (child true (child true (child false (child false (child false stateTree))))) 24 2 2024 6072091 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem chunk0001 :
    Chunk (child true (child false (child false (child false stateTree)))) 25 1 12650 4374760328 :=
  join (child true (child false (child false (child false stateTree)))) (n:=24) (k:=1) (by decide +kernel) chunk00010 chunk00011

theorem chunk000 :
    Chunk (child false (child false (child false stateTree))) 26 0 65780 13783963455 :=
  join (child false (child false (child false stateTree))) (n:=25) (k:=0) (by decide +kernel) chunk0000 chunk0001

theorem chunk001000000 :
    Chunk (child false (child false (child false (child false (child false (child false (child true (child false (child false stateTree))))))))) 20 1 4845 1641852971 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem chunk001000001 :
    Chunk (child true (child false (child false (child false (child false (child false (child true (child false (child false stateTree))))))))) 20 2 1140 391676760 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem chunk00100000 :
    Chunk (child false (child false (child false (child false (child false (child true (child false (child false stateTree)))))))) 21 1 5985 2033529731 :=
  join (child false (child false (child false (child false (child false (child true (child false (child false stateTree)))))))) (n:=20) (k:=1) (by decide +kernel) chunk001000000 chunk001000001

theorem chunk00100001 :
    Chunk (child true (child false (child false (child false (child false (child true (child false (child false stateTree)))))))) 21 2 1330 644534500 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem chunk0010000 :
    Chunk (child false (child false (child false (child false (child true (child false (child false stateTree))))))) 22 1 7315 2678064231 :=
  join (child false (child false (child false (child false (child true (child false (child false stateTree))))))) (n:=21) (k:=1) (by decide +kernel) chunk00100000 chunk00100001

theorem chunk0010001 :
    Chunk (child true (child false (child false (child false (child true (child false (child false stateTree))))))) 22 2 1540 786156511 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem chunk001000 :
    Chunk (child false (child false (child false (child true (child false (child false stateTree)))))) 23 1 8855 3464220742 :=
  join (child false (child false (child false (child true (child false (child false stateTree)))))) (n:=22) (k:=1) (by decide +kernel) chunk0010000 chunk0010001

theorem chunk001001 :
    Chunk (child true (child false (child false (child true (child false (child false stateTree)))))) 23 2 1771 135173444 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem chunk00100 :
    Chunk (child false (child false (child true (child false (child false stateTree))))) 24 1 10626 3599394186 :=
  join (child false (child false (child true (child false (child false stateTree))))) (n:=23) (k:=1) (by decide +kernel) chunk001000 chunk001001

theorem chunk00101 :
    Chunk (child true (child false (child true (child false (child false stateTree))))) 24 2 2024 52845035 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem chunk0010 :
    Chunk (child false (child true (child false (child false stateTree)))) 25 1 12650 3652239221 :=
  join (child false (child true (child false (child false stateTree)))) (n:=24) (k:=1) (by decide +kernel) chunk00100 chunk00101

theorem chunk0011 :
    Chunk (child true (child true (child false (child false stateTree)))) 25 2 2300 7389883 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem chunk001 :
    Chunk (child true (child false (child false stateTree))) 26 1 14950 3659629104 :=
  join (child true (child false (child false stateTree))) (n:=25) (k:=1) (by decide +kernel) chunk0010 chunk0011

theorem chunk00 :
    Chunk (child false (child false stateTree)) 27 0 80730 17443592559 :=
  join (child false (child false stateTree)) (n:=26) (k:=0) (by decide +kernel) chunk000 chunk001

theorem chunk010000000 :
    Chunk (child false (child false (child false (child false (child false (child false (child false (child true (child false stateTree))))))))) 20 1 4845 1133076220 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem chunk010000001 :
    Chunk (child true (child false (child false (child false (child false (child false (child false (child true (child false stateTree))))))))) 20 2 1140 181803354 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem chunk01000000 :
    Chunk (child false (child false (child false (child false (child false (child false (child true (child false stateTree)))))))) 21 1 5985 1314879574 :=
  join (child false (child false (child false (child false (child false (child false (child true (child false stateTree)))))))) (n:=20) (k:=1) (by decide +kernel) chunk010000000 chunk010000001

theorem chunk01000001 :
    Chunk (child true (child false (child false (child false (child false (child false (child true (child false stateTree)))))))) 21 2 1330 341810912 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem chunk0100000 :
    Chunk (child false (child false (child false (child false (child false (child true (child false stateTree))))))) 22 1 7315 1656690486 :=
  join (child false (child false (child false (child false (child false (child true (child false stateTree))))))) (n:=21) (k:=1) (by decide +kernel) chunk01000000 chunk01000001

theorem chunk0100001 :
    Chunk (child true (child false (child false (child false (child false (child true (child false stateTree))))))) 22 2 1540 487439419 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem chunk010000 :
    Chunk (child false (child false (child false (child false (child true (child false stateTree)))))) 23 1 8855 2144129905 :=
  join (child false (child false (child false (child false (child true (child false stateTree)))))) (n:=22) (k:=1) (by decide +kernel) chunk0100000 chunk0100001

theorem chunk010001 :
    Chunk (child true (child false (child false (child false (child true (child false stateTree)))))) 23 2 1771 189392725 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem chunk01000 :
    Chunk (child false (child false (child false (child true (child false stateTree))))) 24 1 10626 2333522630 :=
  join (child false (child false (child false (child true (child false stateTree))))) (n:=23) (k:=1) (by decide +kernel) chunk010000 chunk010001

theorem chunk01001 :
    Chunk (child true (child false (child false (child true (child false stateTree))))) 24 2 2024 288126765 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem chunk0100 :
    Chunk (child false (child false (child true (child false stateTree)))) 25 1 12650 2621649395 :=
  join (child false (child false (child true (child false stateTree)))) (n:=24) (k:=1) (by decide +kernel) chunk01000 chunk01001

theorem chunk0101 :
    Chunk (child true (child false (child true (child false stateTree)))) 25 2 2300 189616755 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem chunk010 :
    Chunk (child false (child true (child false stateTree))) 26 1 14950 2811266150 :=
  join (child false (child true (child false stateTree))) (n:=25) (k:=1) (by decide +kernel) chunk0100 chunk0101

theorem chunk011 :
    Chunk (child true (child true (child false stateTree))) 26 2 2600 18727820 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem chunk01 :
    Chunk (child true (child false stateTree)) 27 1 17550 2829993970 :=
  join (child true (child false stateTree)) (n:=26) (k:=1) (by decide +kernel) chunk010 chunk011

theorem chunk0 :
    Chunk (child false stateTree) 28 0 98280 20273586529 :=
  join (child false stateTree) (n:=27) (k:=0) (by decide +kernel) chunk00 chunk01

theorem chunk100000000 :
    Chunk (child false (child false (child false (child false (child false (child false (child false (child false (child true stateTree))))))))) 20 1 4845 1673661226 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem chunk100000001 :
    Chunk (child true (child false (child false (child false (child false (child false (child false (child false (child true stateTree))))))))) 20 2 1140 309060119 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem chunk10000000 :
    Chunk (child false (child false (child false (child false (child false (child false (child false (child true stateTree)))))))) 21 1 5985 1982721345 :=
  join (child false (child false (child false (child false (child false (child false (child false (child true stateTree)))))))) (n:=20) (k:=1) (by decide +kernel) chunk100000000 chunk100000001

theorem chunk10000001 :
    Chunk (child true (child false (child false (child false (child false (child false (child false (child true stateTree)))))))) 21 2 1330 645818207 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem chunk1000000 :
    Chunk (child false (child false (child false (child false (child false (child false (child true stateTree))))))) 22 1 7315 2628539552 :=
  join (child false (child false (child false (child false (child false (child false (child true stateTree))))))) (n:=21) (k:=1) (by decide +kernel) chunk10000000 chunk10000001

theorem chunk1000001 :
    Chunk (child true (child false (child false (child false (child false (child false (child true stateTree))))))) 22 2 1540 836236449 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem chunk100000 :
    Chunk (child false (child false (child false (child false (child false (child true stateTree)))))) 23 1 8855 3464776001 :=
  join (child false (child false (child false (child false (child false (child true stateTree)))))) (n:=22) (k:=1) (by decide +kernel) chunk1000000 chunk1000001

theorem chunk100001 :
    Chunk (child true (child false (child false (child false (child false (child true stateTree)))))) 23 2 1771 7377210 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem chunk10000 :
    Chunk (child false (child false (child false (child false (child true stateTree))))) 24 1 10626 3472153211 :=
  join (child false (child false (child false (child false (child true stateTree))))) (n:=23) (k:=1) (by decide +kernel) chunk100000 chunk100001

theorem chunk10001 :
    Chunk (child true (child false (child false (child false (child true stateTree))))) 24 2 2024 52801869 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem chunk1000 :
    Chunk (child false (child false (child false (child true stateTree)))) 25 1 12650 3524955080 :=
  join (child false (child false (child false (child true stateTree)))) (n:=24) (k:=1) (by decide +kernel) chunk10000 chunk10001

theorem chunk1001 :
    Chunk (child true (child false (child false (child true stateTree)))) 25 2 2300 135157186 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem chunk100 :
    Chunk (child false (child false (child true stateTree))) 26 1 14950 3660112266 :=
  join (child false (child false (child true stateTree))) (n:=25) (k:=1) (by decide +kernel) chunk1000 chunk1001

theorem chunk101 :
    Chunk (child true (child false (child true stateTree))) 26 2 2600 257279905 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem chunk10 :
    Chunk (child false (child true stateTree)) 27 1 17550 3917392171 :=
  join (child false (child true stateTree)) (n:=26) (k:=1) (by decide +kernel) chunk100 chunk101

theorem chunk11 :
    Chunk (child true (child true stateTree)) 27 2 2925 18819762 :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem chunk1 :
    Chunk (child true stateTree) 28 1 20475 3936211933 :=
  join (child true stateTree) (n:=27) (k:=1) (by decide +kernel) chunk10 chunk11

theorem chunk :
    Chunk stateTree 29 0 118755 24209798462 :=
  join stateTree (n:=28) (k:=0) (by decide +kernel) chunk0 chunk1

end Kagome.Isotropic
