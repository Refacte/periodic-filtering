"""Recompile local modules and audit their declared public results. Run with Lake's environment."""
from pathlib import Path
import sys, os, re, hashlib, subprocess, tempfile

if "LEAN_PATH" in os.environ:
    os.environ["LEAN_PATH"] = os.pathsep.join(os.path.abspath(v) for v in os.environ["LEAN_PATH"].split(os.pathsep) if v)

ROOT = Path(__file__).resolve().parent
modules = "Geometry71 Products71 Dominance71 Rolle71 Envelope71 Margins71 Sharp71 Bridge72 Uniform72 Energy72 Taps73 Mass73 Tail73 Realization74 Switch74 Cancellation74 Matching75 History75 Terminal75 Decrement76 Inversion76 Probe76 Support77 Taper77 Brake77 Cluster78 Bridge78 Decay78 Stationary79 Residual79 Panel79 Spacing79 Centered79 Hermite80 Folding80 Block80 Panel80 Ratio80 Taper80 Seam81 Guard82 Overlap82 Activation83 Rank83 Fold83 Degree83 Ages84 Panel84 Local84 Caps84 Bins85 Sharp85 Noise85 Witness85 Chord86 Energy86 Escape86 Trace86 Return86 Minimum87 Switches87 Threshold87 Faces87 Seams88 Dual88 Lag88 Barrier88 Rates89 Orbit89 Budget89 Join89 Support90 Secant90 Sharp90 Price90 Joint91 Tie91 Prefix92 Normalize92 Crossing92 Gain92 Orbit93 Quartic93 Finite93 Enclosure94 Cascade94 Hankel94 Binary94 Fold95 Hankel95 Round95 Moment95 Branch96 Bilateral96 Isolation96 Realize96 Cone97 Volume97 Scale97 Price97 Center98 Parity98 Margin98 Front98 Cut99 Drift99 Volterra99 Borel99 Triple99 Charge100 Rate100 Mesh100 Slit100 Forcing101 Frame101 Motion101 Inversion101 Startup102 Subtract102 Coordinate102 Band102 LagPair103 Transport103 FoldScale103 Increment103 Terminal104 Cycle104 Wiener104 Transfer104 OrbitJet105 Gevrey105 Divergence105 Remainder105 Ray106 Window106 Projection106 Nested106 Symbol107 Transport107 Weight107 Spatial107 Capsule108 Observer108 Cone108 Terminal108 Samples108 Force109 Phase109 Divergence109 Normal110 Trees110 Radius110 Series111 Weights111 Parity111 Slit111 Onset112 Relative112 Weighted112 Slit113 Integral113 Phase113 Tail114 Jet114 Crossover113 Band114 Norm114 Onset115 Collar115 Recovery116 Energy116 Alias116 FreeHead117 Envelope117 Bridge117 Assembly117 Transpose118 Eliminate118 Radius118 Layers118 Box118 Cubic119 Triangular119 Cutoff119 Readout119 Slots120 Blocks120 Bands120 Scalar120 Pair120 Residual121 Chain121 Inverse121 Convex121 Tangent121 Fold121 Weight122 Linear122 Eliminate122 Cubic122 Barrier122 Support122 Ball123 Bellman123 Euler123 Project123 Trace123 Walk123 Down124 Clip124 Physical124 Print124 Radius124 Tilt124 Balance125 Cross125 Envelope125 Jet125 Secant125 Window125 Abel126 Contact126 Edge126 Gram126 Panel126 Threshold126 Cone126 Cert127 Proof1091v127 Proof1063v127 Proof1082v127 Proof1056v127 Price128 Cover128 Panel128 Angular128 Moment128 Detector128 AngularBound128 Transfer128 Location128 Coefficient129 Stable129 Innovation129 Price129 Hankel129 Upper129 Margin129".split()
allowed = {"propext", "Classical.choice", "Quot.sound"}
def check(ok, msg):
    if not ok:
        raise RuntimeError(msg)
def execute(*args, env=None):
    p = subprocess.run(args, cwd=ROOT, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                       encoding="utf8")
    if p.returncode:
        print(p.stdout)
        p.check_returncode()
    return p.stdout.strip()

def run():
    tc = (ROOT/"lean-toolchain").read_text(encoding="utf8").strip()
    cmd = ["elan", "run", tc, "lean"] if sys.argv[1:] == ["--cached"] else ["lean"]
    version = execute(*cmd, "--version")
    check("version "+tc.split(":v")[-1]+"," in version, version)
    print(version,flush=True)
    check({p.stem for p in ROOT.glob("*.lean")} == set(modules), "Unexpected source inventory")
    count = 0
    with tempfile.TemporaryDirectory() as td:
        env = dict(os.environ)
        env["LEAN_PATH"] = td + os.pathsep + env.get("LEAN_PATH","")
        for m in modules:
            path = ROOT/(m+".lean")
            content = path.read_text(encoding="utf8")
            names = re.findall(r"^#print axioms (\S+)", content, re.M)
            check(names and len(names) == len(set(names)), "Missing or duplicate declaration checks in "+m)
            check(not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b",content),m)
            out = execute(*cmd,"-DwarningAsError=true","-o",str(Path(td)/(m+".olean")),path.name,env=env)
            checks = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",out)
            checks += [(n,"") for n in re.findall(r"'([^']+)' does not depend on any axioms",out)]
            check(len(checks) == len(names),(m,out))
            for n in names:
                rows = [v for name,v in checks if name == n or name.endswith("."+n)]
                check(len(rows)==1 and {a.strip() for a in rows[0].split(",") if a.strip()} <= allowed,(m,n,rows))
            print("PASS",path.name,hashlib.sha256(path.read_bytes()).hexdigest(),flush=True)
            print(out,flush=True)
            count += len(checks)
    print("PASS",len(modules),"modules,",count,"public declaration checks")
if __name__ == "__main__":
    check(sys.argv[1:] in ([],["--cached"]), "Usage: python -B check.py [--cached]")
    run()

