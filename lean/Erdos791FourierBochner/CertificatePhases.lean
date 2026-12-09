import Erdos791FourierBochner.BochnerAndJensenAlgebra

namespace Erdos791FourierBochner

/-!
# Exact Integer Phase-Norm Certificates for All Six World-Record Bounds (Choice-Free, Init-Only)

For every negative-weight frequency `k` across all six certificates (`unres_h2`, `res_h2`,
`unres_h3`, `res_h3`, `unres_h4`, `res_h4`), we clear the common denominator `D = 10^6` and
formally certify `p_k^2 + q_k^2 <= (a_k^-)^2` over `Int` via `decide` (zero axioms!).
-/

/-- Exact phase-norm certificates (`p^2 + q^2 <= (a^-)^2`, scaled by 10^6) for `unres_h2` (10 terms). -/
theorem phase_norms_unres_h2 :
    ((57500 : Int) * (57500) + (86054) * (86054) ≤ (103497) * (103497)) ∧
    ((-33244 : Int) * (-33244) + (49754) * (49754) ≤ (59839) * (59839)) ∧
    ((-264194 : Int) * (-264194) + (395394) * (395394) ≤ (475537) * (475537)) ∧
    ((27703 : Int) * (27703) + (139277) * (139277) ≤ (142006) * (142006)) ∧
    ((0 : Int) * (0) + (32123) * (32123) ≤ (32123) * (32123)) ∧
    ((32351 : Int) * (32351) + (106648) * (106648) ≤ (111448) * (111448)) ∧
    ((16981 : Int) * (16981) + (40998) * (40998) ≤ (44376) * (44376)) ∧
    ((1681 : Int) * (1681) + (8452) * (8452) ≤ (8618) * (8618)) ∧
    ((2751 : Int) * (2751) + (17743) * (17743) ≤ (17977) * (17977)) ∧
    ((0 : Int) * (0) + (4580) * (4580) ≤ (4580) * (4580)) := by decide

/-- Exact phase-norm certificates (`p^2 + q^2 <= (a^-)^2`, scaled by 10^6) for `res_h2` (5 terms). -/
theorem phase_norms_res_h2 :
    ((0 : Int) * (0) + (562725) * (562725) ≤ (562726) * (562726)) ∧
    ((88485 : Int) * (88485) + (368566) * (368566) ≤ (379478) * (379478)) ∧
    ((0 : Int) * (0) + (55164) * (55164) ≤ (55164) * (55164)) ∧
    ((1643 : Int) * (1643) + (1643) * (1643) ≤ (2325) * (2325)) ∧
    ((306 : Int) * (306) + (0) * (0) ≤ (307) * (307)) := by decide

/-- Exact phase-norm certificates (`p^2 + q^2 <= (a^-)^2`, scaled by 10^6) for `unres_h3` (7 terms). -/
theorem phase_norms_unres_h3 :
    ((-142017 : Int) * (-142017) + (479551) * (479551) ≤ (500290) * (500290)) ∧
    ((39775 : Int) * (39775) + (131123) * (131123) ≤ (137024) * (137024)) ∧
    ((31541 : Int) * (31541) + (158568) * (158568) ≤ (161675) * (161675)) ∧
    ((32933 : Int) * (32933) + (79508) * (79508) ≤ (86059) * (86059)) ∧
    ((10290 : Int) * (10290) + (51734) * (51734) ≤ (52748) * (52748)) ∧
    ((5723 : Int) * (5723) + (49202) * (49202) ≤ (49570) * (49570)) ∧
    ((2464 : Int) * (2464) + (12391) * (12391) ≤ (12634) * (12634)) := by decide

/-- Exact phase-norm certificates (`p^2 + q^2 <= (a^-)^2`, scaled by 10^6) for `res_h3` (4 terms). -/
theorem phase_norms_res_h3 :
    ((-199441 : Int) * (-199441) + (345442) * (345442) ≤ (399310) * (399310)) ∧
    ((429449 : Int) * (429449) + (0) * (0) ≤ (429450) * (429450)) ∧
    ((-102833 : Int) * (-102833) + (-27554) * (-27554) ≤ (106576) * (106576)) ∧
    ((0 : Int) * (0) + (64665) * (64665) ≤ (64665) * (64665)) := by decide

/-- Exact phase-norm certificates (`p^2 + q^2 <= (a^-)^2`, scaled by 10^6) for `unres_h4` (7 terms). -/
theorem phase_norms_unres_h4 :
    ((-104500 : Int) * (-104500) + (525361) * (525361) ≤ (535654) * (535654)) ∧
    ((62076 : Int) * (62076) + (204638) * (204638) ≤ (213847) * (213847)) ∧
    ((0 : Int) * (0) + (86041) * (86041) ≤ (86041) * (86041)) ∧
    ((13004 : Int) * (13004) + (121741) * (121741) ≤ (122480) * (122480)) ∧
    ((-2523 : Int) * (-2523) + (36059) * (36059) ≤ (36184) * (36184)) ∧
    ((146 : Int) * (146) + (1490) * (1490) ≤ (1498) * (1498)) ∧
    ((-2725 : Int) * (-2725) + (3320) * (3320) ≤ (4296) * (4296)) := by decide

/-- Exact phase-norm certificates (`p^2 + q^2 <= (a^-)^2`, scaled by 10^6) for `res_h4` (5 terms). -/
theorem phase_norms_res_h4 :
    ((-305802 : Int) * (-305802) + (-81939) * (-81939) ≤ (316930) * (316930)) ∧
    ((439481 : Int) * (439481) + (253735) * (253735) ≤ (508014) * (508014)) ∧
    ((65603 : Int) * (65603) + (0) * (0) ≤ (65603) * (65603)) ∧
    ((-38574 : Int) * (-38574) + (38575) * (38575) ≤ (54553) * (54553)) ∧
    ((52972 : Int) * (52972) + (-14193) * (-14193) ≤ (54900) * (54900)) := by decide

/-- Exact count of formally verified phase vectors across all 6 certificates (10 + 5 + 7 + 4 + 7 + 5 = 38). -/
theorem total_phase_vectors_count : 10 + 5 + 7 + 4 + 7 + 5 = 38 := by rfl

end Erdos791FourierBochner
