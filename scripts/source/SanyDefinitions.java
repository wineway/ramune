import java.util.Arrays;
import java.util.stream.Collectors;
import tla2sany.drivers.SANY;
import tla2sany.modanalyzer.SpecObj;
import tla2sany.semantic.*;

/** Export selected, resolved TLA+ operator trees. Never interpret source text as a formula. */
final class SanyDefinitions {
    static String quote(Object value) {
        String text = value.toString();
        if (text.chars().anyMatch(c -> c < 32)) throw new IllegalArgumentException(text);
        return "\"" + text.replace("\\", "\\\\").replace("\"", "\\\"") + "\"";
    }

    static String names(FormalParamNode[] params) {
        return Arrays.stream(params).map(p -> quote(p.getName()))
            .collect(Collectors.joining(",", "[", "]"));
    }

    static String origin(SymbolNode symbol) {
        if (symbol instanceof FormalParamNode) return "parameter";
        if (symbol instanceof OpDefOrDeclNode def &&
            def.getOriginallyDefinedInModuleNode() != null) {
            return def.getOriginallyDefinedInModuleNode().getName().toString();
        }
        return "builtin";
    }

    static String expr(ExprOrOpArgNode e) {
        if (e instanceof NumeralNode n && n.useVal()) return Integer.toString(n.val());
        if (e instanceof StringNode s) return quote(s.getRep());
        if (e instanceof LetInNode local) {
            var bindings = new StringBuilder("[");
            for (var def : local.getLets()) {
                if (def.getArity() != 0 || def.getInRecursive())
                    throw new IllegalArgumentException("Unsupported LET " + def.getName());
                if (bindings.length() > 1) bindings.append(",");
                bindings.append("[").append(quote(def.getName())).append(",")
                    .append(expr(def.getBody())).append("]");
            }
            return "{\"let\":" + bindings + "],\"body\":" + expr(local.getBody()) + "}";
        }
        if (!(e instanceof OpApplNode call)) {
            throw new IllegalArgumentException("Unsupported " + e.getClass() + " at " + e.getLocation());
        }
        var op = call.getOperator();
        var fields = new StringBuilder("{\"op\":").append(quote(op.getName()))
            .append(",\"origin\":").append(quote(origin(op)));
        var bounds = call.getBdedQuantBounds();
        if (bounds != null && bounds.length != 0) {
            fields.append(",\"bounds\":[");
            for (int i = 0; i < bounds.length; i++) {
                if (call.isBdedQuantATuple()[i]) throw new IllegalArgumentException("tuple binder");
                if (i != 0) fields.append(",");
                fields.append("[").append(names(call.getBdedQuantSymbolLists()[i])).append(",")
                    .append(expr(bounds[i])).append("]");
            }
            fields.append("]");
        }
        return fields.append(",\"args\":").append(Arrays.stream(call.getArgs())
            .map(SanyDefinitions::expr).collect(Collectors.joining(",", "[", "]"))).append("}").toString();
    }

    public static void main(String[] args) throws Exception {
        for (String request : args) {
            String[] parts = request.split(":");
            String file = parts[0] + ".tla";
            var spec = new SpecObj(file);
            if (SANY.frontEndMain(spec, file, System.err) != 0 || spec.getErrorLevel() != 0)
                throw new IllegalArgumentException("SANY rejected " + file);
            ModuleNode module = spec.getRootModule();
            for (String name : parts[1].split(",")) {
                OpDefNode def = module.getOpDef(name);
                if (def == null || !origin(def).equals(parts[0]) || def.getSource() != def ||
                    def.getInRecursive() || def.isLocal())
                    throw new IllegalArgumentException("Missing or unsupported " + name);
                System.out.println("{\"module\":" + quote(parts[0]) + ",\"name\":" + quote(name)
                    + ",\"params\":" + names(def.getParams()) + ",\"body\":" + expr(def.getBody()) + "}");
            }
        }
    }
}
