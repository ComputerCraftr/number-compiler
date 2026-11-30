theory Comma_Symbolic_N2_First_Round
  imports Comma_Symbolic_N2_First_Sector
begin

text \<open>Each source-sector receipt is checked on the actual exponent and
incoming Entry chart. These local receipts do not supply Future liveness.\<close>

lemma comma_symbolic_n2_sector_3:
  "comma_source_first_sector 3 10 0 16 =
    (208333331,81,Comma_Next (Comma_Entry 4 0 13))"
  by (tactic \<open>Comma_N2_Packet.certify @{context}
    {sector=3,phase=10,offset=16,headroom=144,near_steps=1,
     terminal=81,period=480,cycle=10,digit=6,residual=142,remainder=79}\<close>)

lemma comma_symbolic_n2_sector_4:
  "comma_source_first_sector 4 10 0 13 =
    (185185184,91,Comma_Next (Comma_Entry 5 0 4))"
  by (tactic \<open>Comma_N2_Packet.certify @{context}
    {sector=4,phase=10,offset=13,headroom=267,near_steps=4,
     terminal=91,period=270,cycle=5,digit=3,residual=265,remainder=89}\<close>)

lemma comma_symbolic_n2_sector_5:
  "comma_source_first_sector 5 10 0 4 =
    (142857143,11,Comma_Next (Comma_Entry 6 0 85))"
  by (tactic \<open>Comma_N2_Packet.certify @{context}
    {sector=5,phase=10,offset=4,headroom=56,near_steps=1,
     terminal=11,period=140,cycle=2,digit=4,residual=54,remainder=9}\<close>)

lemma comma_symbolic_n2_sector_6:
  "comma_source_first_sector 6 10 0 85 =
    (178571427,43,Comma_Next (Comma_Entry 7 0 34))"
  by (tactic \<open>Comma_N2_Packet.certify @{context}
    {sector=6,phase=10,offset=85,headroom=115,near_steps=2,
     terminal=43,period=280,cycle=5,digit=5,residual=113,remainder=41}\<close>)

lemma comma_symbolic_n2_sector_7:
  "comma_source_first_sector 7 10 0 34 =
    (192307692,22,Comma_Next (Comma_Entry 8 0 66))"
  by (tactic \<open>Comma_N2_Packet.certify @{context}
    {sector=7,phase=10,offset=34,headroom=86,near_steps=2,
     terminal=22,period=520,cycle=10,digit=4,residual=84,remainder=20}\<close>)

lemma comma_symbolic_n2_sector_8:
  "comma_source_first_sector 8 10 0 66 =
    (208333331,26,Comma_Next (Comma_Entry 9 0 23))"
  by (tactic \<open>Comma_N2_Packet.certify @{context}
    {sector=8,phase=10,offset=66,headroom=94,near_steps=1,
     terminal=26,period=240,cycle=5,digit=6,residual=92,remainder=24}\<close>)

lemma comma_symbolic_n2_sector_9:
  "comma_source_first_sector 9 10 0 23 =
    (185185185,62,Comma_Next (Comma_Entry 1 1 19))"
  by (tactic \<open>Comma_N2_Packet.certify @{context}
    {sector=9,phase=10,offset=23,headroom=257,near_steps=5,
     terminal=62,period=540,cycle=10,digit=3,residual=256,remainder=61}\<close>)

ML \<open>
  val checked = @{thms comma_symbolic_n2_first_sector
    comma_symbolic_n2_sector_3 comma_symbolic_n2_sector_4 comma_symbolic_n2_sector_5 comma_symbolic_n2_sector_6 comma_symbolic_n2_sector_7 comma_symbolic_n2_sector_8 comma_symbolic_n2_sector_9};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "N2 source-sector receipts"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "Oracle in N2 receipts";
  val _ = if Thm_Deps.has_skip_proof checked then error "Skipped N2 receipt" else ();
\<close>

end
