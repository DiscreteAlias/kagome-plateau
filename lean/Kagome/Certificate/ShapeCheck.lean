import Kagome.Certificate.Join
import Kagome.Certificate.Checks

/-! The suffix after each binary prefix is checked by kernel reduction.
Zero means leave the site out. One means occupy it. At internal nodes
the two cases are exhaustive, or the high branch is proved forbidden.
This check reads the positions of leaves, independent of their values. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 150000000
set_option maxRecDepth 16384
namespace Kagome.Local29

theorem shape00000000000 :
    testShape (schedule.drop 11) (child false (child false (child false (child false (child false (child false (child false (child false (child false (child false (child false witness))))))))))) 0 5 = true := by decide +kernel

theorem shape00000000001 :
    testShape (schedule.drop 11) (child true (child false (child false (child false (child false (child false (child false (child false (child false (child false (child false witness))))))))))) 16779776 4 = true := by decide +kernel

theorem shape0000000000 :
    testShape (schedule.drop 10) (child false (child false (child false (child false (child false (child false (child false (child false (child false (child false witness)))))))))) 0 5 = true :=
  allow (child false (child false (child false (child false (child false (child false (child false (child false (child false (child false witness)))))))))) 10 16779776 (schedule.drop 11) 0 5
    (by decide +kernel) shape00000000000 shape00000000001

theorem shape0000000001 :
    testShape (schedule.drop 10) (child true (child false (child false (child false (child false (child false (child false (child false (child false (child false witness)))))))))) 150996224 4 = true := by decide +kernel

theorem shape000000000 :
    testShape (schedule.drop 9) (child false (child false (child false (child false (child false (child false (child false (child false (child false witness))))))))) 0 5 = true :=
  allow (child false (child false (child false (child false (child false (child false (child false (child false (child false witness))))))))) 9 150996224 (schedule.drop 10) 0 5
    (by decide +kernel) shape0000000000 shape0000000001

theorem shape000000001 :
    testShape (schedule.drop 9) (child true (child false (child false (child false (child false (child false (child false (child false (child false witness))))))))) 201327232 4 = true := by decide +kernel

theorem shape00000000 :
    testShape (schedule.drop 8) (child false (child false (child false (child false (child false (child false (child false (child false witness)))))))) 0 5 = true :=
  allow (child false (child false (child false (child false (child false (child false (child false (child false witness)))))))) 8 201327232 (schedule.drop 9) 0 5
    (by decide +kernel) shape000000000 shape000000001

theorem shape00000001 :
    testShape (schedule.drop 8) (child true (child false (child false (child false (child false (child false (child false (child false witness)))))))) 67109184 4 = true := by decide +kernel

theorem shape0000000 :
    testShape (schedule.drop 7) (child false (child false (child false (child false (child false (child false (child false witness))))))) 0 5 = true :=
  allow (child false (child false (child false (child false (child false (child false (child false witness))))))) 7 67109184 (schedule.drop 8) 0 5
    (by decide +kernel) shape00000000 shape00000001

theorem shape0000001 :
    testShape (schedule.drop 7) (child true (child false (child false (child false (child false (child false (child false witness))))))) 2176 4 = true := by decide +kernel

theorem shape000000 :
    testShape (schedule.drop 6) (child false (child false (child false (child false (child false (child false witness)))))) 0 5 = true :=
  allow (child false (child false (child false (child false (child false (child false witness)))))) 6 2176 (schedule.drop 7) 0 5
    (by decide +kernel) shape0000000 shape0000001

theorem shape000001000 :
    testShape (schedule.drop 9) (child false (child false (child false (child true (child false (child false (child false (child false (child false witness))))))))) 17 4 = true := by decide +kernel

theorem shape000001001 :
    testShape (schedule.drop 9) (child true (child false (child false (child true (child false (child false (child false (child false (child false witness))))))))) 201327249 3 = true := by decide +kernel

theorem shape00000100 :
    testShape (schedule.drop 8) (child false (child false (child true (child false (child false (child false (child false (child false witness)))))))) 17 4 = true :=
  allow (child false (child false (child true (child false (child false (child false (child false (child false witness)))))))) 8 201327232 (schedule.drop 9) 17 4
    (by decide +kernel) shape000001000 shape000001001

theorem shape00000101 :
    testShape (schedule.drop 8) (child true (child false (child true (child false (child false (child false (child false (child false witness)))))))) 67109201 3 = true := by decide +kernel

theorem shape0000010 :
    testShape (schedule.drop 7) (child false (child true (child false (child false (child false (child false (child false witness))))))) 17 4 = true :=
  allow (child false (child true (child false (child false (child false (child false (child false witness))))))) 7 67109184 (schedule.drop 8) 17 4
    (by decide +kernel) shape00000100 shape00000101

theorem shape0000011 :
    testShape (schedule.drop 7) (child true (child true (child false (child false (child false (child false (child false witness))))))) 2193 3 = true := by decide +kernel

theorem shape000001 :
    testShape (schedule.drop 6) (child true (child false (child false (child false (child false (child false witness)))))) 17 4 = true :=
  allow (child true (child false (child false (child false (child false (child false witness)))))) 6 2176 (schedule.drop 7) 17 4
    (by decide +kernel) shape0000010 shape0000011

theorem shape00000 :
    testShape (schedule.drop 5) (child false (child false (child false (child false (child false witness))))) 0 5 = true :=
  allow (child false (child false (child false (child false (child false witness))))) 5 17 (schedule.drop 6) 0 5
    (by decide +kernel) shape000000 shape000001

theorem shape000010000 :
    testShape (schedule.drop 9) (child false (child false (child false (child false (child true (child false (child false (child false (child false witness))))))))) 40 4 = true := by decide +kernel

theorem shape000010001 :
    testShape (schedule.drop 9) (child true (child false (child false (child false (child true (child false (child false (child false (child false witness))))))))) 201327272 3 = true := by decide +kernel

theorem shape00001000 :
    testShape (schedule.drop 8) (child false (child false (child false (child true (child false (child false (child false (child false witness)))))))) 40 4 = true :=
  allow (child false (child false (child false (child true (child false (child false (child false (child false witness)))))))) 8 201327232 (schedule.drop 9) 40 4
    (by decide +kernel) shape000010000 shape000010001

theorem shape00001001 :
    testShape (schedule.drop 8) (child true (child false (child false (child true (child false (child false (child false (child false witness)))))))) 67109224 3 = true := by decide +kernel

theorem shape0000100 :
    testShape (schedule.drop 7) (child false (child false (child true (child false (child false (child false (child false witness))))))) 40 4 = true :=
  allow (child false (child false (child true (child false (child false (child false (child false witness))))))) 7 67109184 (schedule.drop 8) 40 4
    (by decide +kernel) shape00001000 shape00001001

theorem shape0000101 :
    testShape (schedule.drop 7) (child true (child false (child true (child false (child false (child false (child false witness))))))) 2216 3 = true := by decide +kernel

theorem shape000010 :
    testShape (schedule.drop 6) (child false (child true (child false (child false (child false (child false witness)))))) 40 4 = true :=
  allow (child false (child true (child false (child false (child false (child false witness)))))) 6 2176 (schedule.drop 7) 40 4
    (by decide +kernel) shape0000100 shape0000101

theorem shape00001 :
    testShape (schedule.drop 5) (child true (child false (child false (child false (child false witness))))) 40 4 = true :=
  block_high (child true (child false (child false (child false (child false witness))))) 5 17 (schedule.drop 6) 40 4
    (by decide +kernel) shape000010

theorem shape0000 :
    testShape (schedule.drop 4) (child false (child false (child false (child false witness)))) 0 5 = true :=
  allow (child false (child false (child false (child false witness)))) 4 40 (schedule.drop 5) 0 5
    (by decide +kernel) shape00000 shape00001

theorem shape000100000 :
    testShape (schedule.drop 9) (child false (child false (child false (child false (child false (child true (child false (child false (child false witness))))))))) 20 4 = true := by decide +kernel

theorem shape000100001 :
    testShape (schedule.drop 9) (child true (child false (child false (child false (child false (child true (child false (child false (child false witness))))))))) 201327252 3 = true := by decide +kernel

theorem shape00010000 :
    testShape (schedule.drop 8) (child false (child false (child false (child false (child true (child false (child false (child false witness)))))))) 20 4 = true :=
  allow (child false (child false (child false (child false (child true (child false (child false (child false witness)))))))) 8 201327232 (schedule.drop 9) 20 4
    (by decide +kernel) shape000100000 shape000100001

theorem shape00010001 :
    testShape (schedule.drop 8) (child true (child false (child false (child false (child true (child false (child false (child false witness)))))))) 67109204 3 = true := by decide +kernel

theorem shape0001000 :
    testShape (schedule.drop 7) (child false (child false (child false (child true (child false (child false (child false witness))))))) 20 4 = true :=
  allow (child false (child false (child false (child true (child false (child false (child false witness))))))) 7 67109184 (schedule.drop 8) 20 4
    (by decide +kernel) shape00010000 shape00010001

theorem shape0001001 :
    testShape (schedule.drop 7) (child true (child false (child false (child true (child false (child false (child false witness))))))) 2196 3 = true := by decide +kernel

theorem shape000100 :
    testShape (schedule.drop 6) (child false (child false (child true (child false (child false (child false witness)))))) 20 4 = true :=
  allow (child false (child false (child true (child false (child false (child false witness)))))) 6 2176 (schedule.drop 7) 20 4
    (by decide +kernel) shape0001000 shape0001001

theorem shape000101 :
    testShape (schedule.drop 6) (child true (child false (child true (child false (child false (child false witness)))))) 21 3 = true := by decide +kernel

theorem shape00010 :
    testShape (schedule.drop 5) (child false (child true (child false (child false (child false witness))))) 20 4 = true :=
  allow (child false (child true (child false (child false (child false witness))))) 5 17 (schedule.drop 6) 20 4
    (by decide +kernel) shape000100 shape000101

theorem shape0001 :
    testShape (schedule.drop 4) (child true (child false (child false (child false witness)))) 20 4 = true :=
  block_high (child true (child false (child false (child false witness)))) 4 40 (schedule.drop 5) 20 4
    (by decide +kernel) shape00010

theorem shape000 :
    testShape (schedule.drop 3) (child false (child false (child false witness))) 0 5 = true :=
  allow (child false (child false (child false witness))) 3 20 (schedule.drop 4) 0 5
    (by decide +kernel) shape0000 shape0001

theorem shape00100000 :
    testShape (schedule.drop 8) (child false (child false (child false (child false (child false (child true (child false (child false witness)))))))) 33554442 4 = true := by decide +kernel

theorem shape00100001 :
    testShape (schedule.drop 8) (child true (child false (child false (child false (child false (child true (child false (child false witness)))))))) 100663626 3 = true := by decide +kernel

theorem shape0010000 :
    testShape (schedule.drop 7) (child false (child false (child false (child false (child true (child false (child false witness))))))) 33554442 4 = true :=
  allow (child false (child false (child false (child false (child true (child false (child false witness))))))) 7 67109184 (schedule.drop 8) 33554442 4
    (by decide +kernel) shape00100000 shape00100001

theorem shape0010001 :
    testShape (schedule.drop 7) (child true (child false (child false (child false (child true (child false (child false witness))))))) 33556618 3 = true := by decide +kernel

theorem shape001000 :
    testShape (schedule.drop 6) (child false (child false (child false (child true (child false (child false witness)))))) 33554442 4 = true :=
  allow (child false (child false (child false (child true (child false (child false witness)))))) 6 2176 (schedule.drop 7) 33554442 4
    (by decide +kernel) shape0010000 shape0010001

theorem shape001001 :
    testShape (schedule.drop 6) (child true (child false (child false (child true (child false (child false witness)))))) 33554459 3 = true := by decide +kernel

theorem shape00100 :
    testShape (schedule.drop 5) (child false (child false (child true (child false (child false witness))))) 33554442 4 = true :=
  allow (child false (child false (child true (child false (child false witness))))) 5 17 (schedule.drop 6) 33554442 4
    (by decide +kernel) shape001000 shape001001

theorem shape00101 :
    testShape (schedule.drop 5) (child true (child false (child true (child false (child false witness))))) 33554474 3 = true := by decide +kernel

theorem shape0010 :
    testShape (schedule.drop 4) (child false (child true (child false (child false witness)))) 33554442 4 = true :=
  allow (child false (child true (child false (child false witness)))) 4 40 (schedule.drop 5) 33554442 4
    (by decide +kernel) shape00100 shape00101

theorem shape001 :
    testShape (schedule.drop 3) (child true (child false (child false witness))) 33554442 4 = true :=
  block_high (child true (child false (child false witness))) 3 20 (schedule.drop 4) 33554442 4
    (by decide +kernel) shape0010

theorem shape00 :
    testShape (schedule.drop 2) (child false (child false witness)) 0 5 = true :=
  allow (child false (child false witness)) 2 33554442 (schedule.drop 3) 0 5
    (by decide +kernel) shape000 shape001

theorem shape0100000 :
    testShape (schedule.drop 7) (child false (child false (child false (child false (child false (child true (child false witness))))))) 50331653 4 = true := by decide +kernel

theorem shape0100001 :
    testShape (schedule.drop 7) (child true (child false (child false (child false (child false (child true (child false witness))))))) 50333829 3 = true := by decide +kernel

theorem shape010000 :
    testShape (schedule.drop 6) (child false (child false (child false (child false (child true (child false witness)))))) 50331653 4 = true :=
  allow (child false (child false (child false (child false (child true (child false witness)))))) 6 2176 (schedule.drop 7) 50331653 4
    (by decide +kernel) shape0100000 shape0100001

theorem shape010001 :
    testShape (schedule.drop 6) (child true (child false (child false (child false (child true (child false witness)))))) 50331669 3 = true := by decide +kernel

theorem shape01000 :
    testShape (schedule.drop 5) (child false (child false (child false (child true (child false witness))))) 50331653 4 = true :=
  allow (child false (child false (child false (child true (child false witness))))) 5 17 (schedule.drop 6) 50331653 4
    (by decide +kernel) shape010000 shape010001

theorem shape01001 :
    testShape (schedule.drop 5) (child true (child false (child false (child true (child false witness))))) 50331693 3 = true := by decide +kernel

theorem shape0100 :
    testShape (schedule.drop 4) (child false (child false (child true (child false witness)))) 50331653 4 = true :=
  allow (child false (child false (child true (child false witness)))) 4 40 (schedule.drop 5) 50331653 4
    (by decide +kernel) shape01000 shape01001

theorem shape0101 :
    testShape (schedule.drop 4) (child true (child false (child true (child false witness)))) 50331669 3 = true := by decide +kernel

theorem shape010 :
    testShape (schedule.drop 3) (child false (child true (child false witness))) 50331653 4 = true :=
  allow (child false (child true (child false witness))) 3 20 (schedule.drop 4) 50331653 4
    (by decide +kernel) shape0100 shape0101

theorem shape01 :
    testShape (schedule.drop 2) (child true (child false witness)) 50331653 4 = true :=
  block_high (child true (child false witness)) 2 33554442 (schedule.drop 3) 50331653 4
    (by decide +kernel) shape010

theorem shape0 :
    testShape (schedule.drop 1) (child false witness) 0 5 = true :=
  allow (child false witness) 1 50331653 (schedule.drop 2) 0 5
    (by decide +kernel) shape00 shape01

theorem shape10000000 :
    testShape (schedule.drop 8) (child false (child false (child false (child false (child false (child false (child false (child true witness)))))))) 16777250 4 = true := by decide +kernel

theorem shape10000001 :
    testShape (schedule.drop 8) (child true (child false (child false (child false (child false (child false (child false (child true witness)))))))) 83886434 3 = true := by decide +kernel

theorem shape1000000 :
    testShape (schedule.drop 7) (child false (child false (child false (child false (child false (child false (child true witness))))))) 16777250 4 = true :=
  allow (child false (child false (child false (child false (child false (child false (child true witness))))))) 7 67109184 (schedule.drop 8) 16777250 4
    (by decide +kernel) shape10000000 shape10000001

theorem shape1000001 :
    testShape (schedule.drop 7) (child true (child false (child false (child false (child false (child false (child true witness))))))) 16779426 3 = true := by decide +kernel

theorem shape100000 :
    testShape (schedule.drop 6) (child false (child false (child false (child false (child false (child true witness)))))) 16777250 4 = true :=
  allow (child false (child false (child false (child false (child false (child true witness)))))) 6 2176 (schedule.drop 7) 16777250 4
    (by decide +kernel) shape1000000 shape1000001

theorem shape10000 :
    testShape (schedule.drop 5) (child false (child false (child false (child false (child true witness))))) 16777250 4 = true :=
  block_high (child false (child false (child false (child false (child true witness))))) 5 17 (schedule.drop 6) 16777250 4
    (by decide +kernel) shape100000

theorem shape10001 :
    testShape (schedule.drop 5) (child true (child false (child false (child false (child true witness))))) 16777258 3 = true := by decide +kernel

theorem shape1000 :
    testShape (schedule.drop 4) (child false (child false (child false (child true witness)))) 16777250 4 = true :=
  allow (child false (child false (child false (child true witness)))) 4 40 (schedule.drop 5) 16777250 4
    (by decide +kernel) shape10000 shape10001

theorem shape1001 :
    testShape (schedule.drop 4) (child true (child false (child false (child true witness)))) 16777270 3 = true := by decide +kernel

theorem shape100 :
    testShape (schedule.drop 3) (child false (child false (child true witness))) 16777250 4 = true :=
  allow (child false (child false (child true witness))) 3 20 (schedule.drop 4) 16777250 4
    (by decide +kernel) shape1000 shape1001

theorem shape101 :
    testShape (schedule.drop 3) (child true (child false (child true witness))) 50331690 3 = true := by decide +kernel

theorem shape10 :
    testShape (schedule.drop 2) (child false (child true witness)) 16777250 4 = true :=
  allow (child false (child true witness)) 2 33554442 (schedule.drop 3) 16777250 4
    (by decide +kernel) shape100 shape101

theorem shape1 :
    testShape (schedule.drop 1) (child true witness) 16777250 4 = true :=
  block_high (child true witness) 1 50331653 (schedule.drop 2) 16777250 4
    (by decide +kernel) shape10

theorem shape :
    testShape schedule witness 0 5 = true :=
  allow witness 0 16777250 (schedule.drop 1) 0 5
    (by decide +kernel) shape0 shape1

end Kagome.Local29
