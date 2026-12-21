import ABC3.SieveKits
import ABC3.SievePanels
import ABC3.SieveCase0_0
import ABC3.SieveCase0_1
import ABC3.SieveCase0_2
import ABC3.SieveCase0_3
import ABC3.SieveCase0_4
import ABC3.SieveCase0_5
import ABC3.SieveCase0_6
import ABC3.SieveCase0_7
import ABC3.SieveCase0_8
import ABC3.SieveCase0_9
import ABC3.SieveCase0_10
import ABC3.SieveCase0_11
import ABC3.SieveCase0_12
import ABC3.SieveCase1_0
import ABC3.SieveCase1_1
import ABC3.SieveCase1_2
import ABC3.SieveCase1_3
import ABC3.SieveCase1_4
import ABC3.SieveCase1_5
import ABC3.SieveCase1_6
import ABC3.SieveCase1_7
import ABC3.SieveCase1_8
import ABC3.SieveCase1_9
import ABC3.SieveCase1_10
import ABC3.SieveCase1_11
import ABC3.SieveCase1_12

namespace ABC3.Sieve

theorem complete {t : Triple} (facts : Twelve.Five t)
    (big : 2^36≤t.c) (sm : t.c<2^215) : t.Cubic := by
  have a : edge 0*t.c ≤ 2^160*t.a := by simp [edge]
  have b : 2^160*t.a ≤ edge 40*t.c := by
    rw [show edge 40=2^159 by decide +kernel]
    have := t.hab;have := t.add;omega
  obtain ⟨i,l,u,hc⟩ := locate t (by decide) a b
  by_cases h0 : i<4
  · exact verified_sector catalog short_kit panel_0 done0_0 done1_0 facts big sm (by omega) h0 hc
  by_cases h1 : i<5
  · exact verified_sector catalog short_kit panel_1 done0_1 done1_1 facts big sm (by omega) h1 hc
  by_cases h2 : i<6
  · exact verified_sector catalog full_kit panel_2 done0_2 done1_2 facts big sm (by omega) h2 hc
  by_cases h3 : i<7
  · exact verified_sector catalog full_kit panel_3 done0_3 done1_3 facts big sm (by omega) h3 hc
  by_cases h4 : i<8
  · exact verified_sector catalog full_kit panel_4 done0_4 done1_4 facts big sm (by omega) h4 hc
  by_cases h5 : i<9
  · exact verified_sector catalog full_kit panel_5 done0_5 done1_5 facts big sm (by omega) h5 hc
  by_cases h6 : i<10
  · exact verified_sector catalog full_kit panel_6 done0_6 done1_6 facts big sm (by omega) h6 hc
  by_cases h7 : i<12
  · exact verified_sector catalog full_kit panel_7 done0_7 done1_7 facts big sm (by omega) h7 hc
  by_cases h8 : i<15
  · exact verified_sector catalog full_kit panel_8 done0_8 done1_8 facts big sm (by omega) h8 hc
  by_cases h9 : i<19
  · exact verified_sector catalog full_kit panel_9 done0_9 done1_9 facts big sm (by omega) h9 hc
  by_cases h10 : i<24
  · exact verified_sector catalog full_kit panel_10 done0_10 done1_10 facts big sm (by omega) h10 hc
  by_cases h11 : i<32
  · exact verified_sector catalog full_kit panel_11 done0_11 done1_11 facts big sm (by omega) h11 hc
  by_cases h12 : i<40
  · exact verified_sector catalog full_kit panel_12 done0_12 done1_12 facts big sm (by omega) h12 hc
  omega

end ABC3.Sieve

