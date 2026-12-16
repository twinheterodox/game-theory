module

public import NashFacets.Datainside
public import NashFacets.BoundaryData
public import NashFacets.Forecast

@[expose] public section
noncomputable section
namespace NashFacets
open Finset Function Metric

namespace Cert

variable {x y z : Point} {f : Sys} {g : Point → ℝ} {s : Mask} {B : Mat}

open SplitFive

set_option maxHeartbeats 2000000 in
theorem recorded (s : Mask) : Exact s (expected s) := by
  have aux : ∀ a b c d e : Option Bool, Exact ![a,b,c,d,e] (expected ![a,b,c,d,e]) := by
    exact (ternary (ternary (ternary (ternary (ternary checked_mmmmm checked_mmmma checked_mmmmb) (ternary checked_mmmam checked_mmmaa checked_mmmab) (ternary checked_mmmbm checked_mmmba checked_mmmbb))
      (ternary (ternary checked_mmamm checked_mmama checked_mmamb) (ternary checked_mmaam checked_mmaaa checked_mmaab) (ternary checked_mmabm checked_mmaba checked_mmabb))
      (ternary (ternary checked_mmbmm checked_mmbma checked_mmbmb) (ternary checked_mmbam checked_mmbaa checked_mmbab) (ternary checked_mmbbm checked_mmbba checked_mmbbb)))
      (ternary (ternary (ternary checked_mammm checked_mamma checked_mammb) (ternary checked_mamam checked_mamaa checked_mamab) (ternary checked_mambm checked_mamba checked_mambb))
      (ternary (ternary checked_maamm checked_maama checked_maamb) (ternary checked_maaam checked_maaaa checked_maaab) (ternary checked_maabm checked_maaba checked_maabb))
      (ternary (ternary checked_mabmm checked_mabma checked_mabmb) (ternary checked_mabam checked_mabaa checked_mabab) (ternary checked_mabbm checked_mabba checked_mabbb)))
      (ternary (ternary (ternary checked_mbmmm checked_mbmma checked_mbmmb) (ternary checked_mbmam checked_mbmaa checked_mbmab) (ternary checked_mbmbm checked_mbmba checked_mbmbb))
      (ternary (ternary checked_mbamm checked_mbama checked_mbamb) (ternary checked_mbaam checked_mbaaa checked_mbaab) (ternary checked_mbabm checked_mbaba checked_mbabb))
      (ternary (ternary checked_mbbmm checked_mbbma checked_mbbmb) (ternary checked_mbbam checked_mbbaa checked_mbbab) (ternary checked_mbbbm checked_mbbba checked_mbbbb))))
      (ternary (ternary (ternary (ternary checked_ammmm checked_ammma checked_ammmb) (ternary checked_ammam checked_ammaa checked_ammab) (ternary checked_ammbm checked_ammba checked_ammbb))
      (ternary (ternary checked_amamm checked_amama checked_amamb) (ternary checked_amaam checked_amaaa checked_amaab) (ternary checked_amabm checked_amaba checked_amabb))
      (ternary (ternary checked_ambmm checked_ambma checked_ambmb) (ternary checked_ambam checked_ambaa checked_ambab) (ternary checked_ambbm checked_ambba checked_ambbb)))
      (ternary (ternary (ternary checked_aammm checked_aamma checked_aammb) (ternary checked_aamam checked_aamaa checked_aamab) (ternary checked_aambm checked_aamba checked_aambb))
      (ternary (ternary checked_aaamm checked_aaama checked_aaamb) (ternary checked_aaaam checked_aaaaa checked_aaaab) (ternary checked_aaabm checked_aaaba checked_aaabb))
      (ternary (ternary checked_aabmm checked_aabma checked_aabmb) (ternary checked_aabam checked_aabaa checked_aabab) (ternary checked_aabbm checked_aabba checked_aabbb)))
      (ternary (ternary (ternary checked_abmmm checked_abmma checked_abmmb) (ternary checked_abmam checked_abmaa checked_abmab) (ternary checked_abmbm checked_abmba checked_abmbb))
      (ternary (ternary checked_abamm checked_abama checked_abamb) (ternary checked_abaam checked_abaaa checked_abaab) (ternary checked_ababm checked_ababa checked_ababb))
      (ternary (ternary checked_abbmm checked_abbma checked_abbmb) (ternary checked_abbam checked_abbaa checked_abbab) (ternary checked_abbbm checked_abbba checked_abbbb))))
      (ternary (ternary (ternary (ternary checked_bmmmm checked_bmmma checked_bmmmb) (ternary checked_bmmam checked_bmmaa checked_bmmab) (ternary checked_bmmbm checked_bmmba checked_bmmbb))
      (ternary (ternary checked_bmamm checked_bmama checked_bmamb) (ternary checked_bmaam checked_bmaaa checked_bmaab) (ternary checked_bmabm checked_bmaba checked_bmabb))
      (ternary (ternary checked_bmbmm checked_bmbma checked_bmbmb) (ternary checked_bmbam checked_bmbaa checked_bmbab) (ternary checked_bmbbm checked_bmbba checked_bmbbb)))
      (ternary (ternary (ternary checked_bammm checked_bamma checked_bammb) (ternary checked_bamam checked_bamaa checked_bamab) (ternary checked_bambm checked_bamba checked_bambb))
      (ternary (ternary checked_baamm checked_baama checked_baamb) (ternary checked_baaam checked_baaaa checked_baaab) (ternary checked_baabm checked_baaba checked_baabb))
      (ternary (ternary checked_babmm checked_babma checked_babmb) (ternary checked_babam checked_babaa checked_babab) (ternary checked_babbm checked_babba checked_babbb)))
      (ternary (ternary (ternary checked_bbmmm checked_bbmma checked_bbmmb) (ternary checked_bbmam checked_bbmaa checked_bbmab) (ternary checked_bbmbm checked_bbmba checked_bbmbb))
      (ternary (ternary checked_bbamm checked_bbama checked_bbamb) (ternary checked_bbaam checked_bbaaa checked_bbaab) (ternary checked_bbabm checked_bbaba checked_bbabb))
      (ternary (ternary checked_bbbmm checked_bbbma checked_bbbmb) (ternary checked_bbbam checked_bbbaa checked_bbbab) (ternary checked_bbbbm checked_bbbba checked_bbbbb)))))
  have he : ![s 0, s 1, s 2, s 3, s 4] = s := by
    funext i
    fin_cases i <;> rfl
  simpa only [he] using aux (s 0) (s 1) (s 2) (s 3) (s 4)

end Cert

end NashFacets
