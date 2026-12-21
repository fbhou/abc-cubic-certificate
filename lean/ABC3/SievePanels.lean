import ABC3.SieveSector
namespace ABC3.Sieve
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem panel_0 : correct zone0 6 0 4 := by decide +kernel

theorem panel_1 : correct zone1 6 4 5 := by decide +kernel

theorem panel_2 : correct zone2 8 5 6 := by decide +kernel

theorem panel_3 : correct zone3 8 6 7 := by decide +kernel

theorem panel_4 : correct zone4 8 7 8 := by decide +kernel

theorem panel_5 : correct zone5 8 8 9 := by decide +kernel

theorem panel_6 : correct zone6 8 9 10 := by decide +kernel

theorem panel_7 : correct zone7 8 10 12 := by decide +kernel

theorem panel_8 : correct zone8 8 12 15 := by decide +kernel

theorem panel_9 : correct zone9 8 15 19 := by decide +kernel

theorem panel_10 : correct zone10 8 19 24 := by decide +kernel

theorem panel_11 : correct zone11 8 24 32 := by decide +kernel

theorem panel_12 : correct zone12 8 32 40 := by decide +kernel
end ABC3.Sieve
