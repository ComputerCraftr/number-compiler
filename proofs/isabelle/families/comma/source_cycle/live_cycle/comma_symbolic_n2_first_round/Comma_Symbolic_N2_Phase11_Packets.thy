theory Comma_Symbolic_N2_Phase11_Packets
  imports Comma_Symbolic_N2_First_Sector
begin

text \<open>Each source-sector packet binds the actual source exponent, ordered
Entry offset and exact elapsed duration. It does not certify graph liveness.\<close>

lemma comma_symbolic_n2_phase11_sector_1:
  "comma_source_first_sector 1 11 0 19 =
    (2173913044,17,Comma_Next (Comma_Entry 2 0 15))"
  by (tactic \<open>Comma_N2_Packet.certify @{context}
    {sector=1,phase=11,offset=19,headroom=141,near_steps=4,
     terminal=17,period=460,cycle=10,digit=9,residual=139,remainder=15}\<close>)

lemma comma_symbolic_n2_phase11_sector_2:
  "comma_source_first_sector 2 11 0 15 =
    (1923076922,21,Comma_Next (Comma_Entry 3 0 72))"
  by (tactic \<open>Comma_N2_Packet.certify @{context}
    {sector=2,phase=11,offset=15,headroom=145,near_steps=2,
     terminal=21,period=260,cycle=5,digit=5,residual=143,remainder=19}\<close>)

lemma comma_symbolic_n2_phase11_sector_3:
  "comma_source_first_sector 3 11 0 72 =
    (2083333332,12,Comma_Next (Comma_Entry 4 0 72))"
  by (tactic \<open>Comma_N2_Packet.certify @{context}
    {sector=3,phase=11,offset=72,headroom=88,near_steps=2,
     terminal=12,period=480,cycle=10,digit=2,residual=86,remainder=10}\<close>)

lemma comma_symbolic_n2_phase11_sector_4:
  "comma_source_first_sector 4 11 0 72 =
    (2272727271,24,Comma_Next (Comma_Entry 5 0 41))"
  by (tactic \<open>Comma_N2_Packet.certify @{context}
    {sector=4,phase=11,offset=72,headroom=48,near_steps=1,
     terminal=24,period=220,cycle=5,digit=2,residual=46,remainder=22}\<close>)

lemma comma_symbolic_n2_phase11_sector_5:
  "comma_source_first_sector 5 11 0 41 =
    (2499999999,24,Comma_Next (Comma_Entry 6 0 42))"
  by (tactic \<open>Comma_N2_Packet.certify @{context}
    {sector=5,phase=11,offset=41,headroom=39,near_steps=1,
     terminal=24,period=80,cycle=2,digit=1,residual=37,remainder=22}\<close>)

lemma comma_symbolic_n2_phase11_sector_6:
  "comma_source_first_sector 6 11 0 42 =
    (2173913042,6,Comma_Next (Comma_Entry 7 0 41))"
  by (tactic \<open>Comma_N2_Packet.certify @{context}
    {sector=6,phase=11,offset=42,headroom=118,near_steps=2,
     terminal=6,period=230,cycle=5,digit=2,residual=116,remainder=4}\<close>)

lemma comma_symbolic_n2_phase11_sector_7:
  "comma_source_first_sector 7 11 0 41 =
    (1923076922,15,Comma_Next (Comma_Entry 8 0 43))"
  by (tactic \<open>Comma_N2_Packet.certify @{context}
    {sector=7,phase=11,offset=41,headroom=119,near_steps=2,
     terminal=15,period=520,cycle=10,digit=1,residual=117,remainder=13}\<close>)

lemma comma_symbolic_n2_phase11_sector_8:
  "comma_source_first_sector 8 11 0 43 =
    (1724137930,17,Comma_Next (Comma_Entry 9 0 22))"
  by (tactic \<open>Comma_N2_Packet.certify @{context}
    {sector=8,phase=11,offset=43,headroom=17,near_steps=0,
     terminal=17,period=290,cycle=5,digit=3,residual=15,remainder=15}\<close>)

lemma comma_symbolic_n2_phase11_sector_9:
  "comma_source_first_sector 9 11 0 22 =
    (1851851853,21,Comma_Next (Comma_Entry 1 1 70))"
  by (tactic \<open>Comma_N2_Packet.certify @{context}
    {sector=9,phase=11,offset=22,headroom=78,near_steps=3,
     terminal=21,period=540,cycle=10,digit=2,residual=77,remainder=20}\<close>)

ML \<open>
  val checked = @{thms comma_symbolic_n2_phase11_sector_1 comma_symbolic_n2_phase11_sector_2 comma_symbolic_n2_phase11_sector_3 comma_symbolic_n2_phase11_sector_4 comma_symbolic_n2_phase11_sector_5 comma_symbolic_n2_phase11_sector_6 comma_symbolic_n2_phase11_sector_7 comma_symbolic_n2_phase11_sector_8 comma_symbolic_n2_phase11_sector_9};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "N2 source-sector receipts"
    (Comma_Proof_Dependency_Audit.native_paths @
      Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
  val _ = if null (Thm_Deps.all_oracles checked) then () else error "Oracle in N2 receipts";
  val _ = if Thm_Deps.has_skip_proof checked then error "Skipped N2 receipt" else ();
\<close>

end
