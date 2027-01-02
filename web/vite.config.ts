import { defineConfig } from "vite";

// Keep standalone demos available for local development and testing.
const demos = {
  gallery: "gallery.html",
  scrubber: "scrubber.html",
  pendulum: "pendulum.html",
  branch: "branch.html",
  chaos: "chaos.html",
  schedule: "schedule.html",
  teleport: "teleport.html",
  "teleport-recv": "teleport-recv.html",
  merkle: "merkle.html",
  incr: "incr.html",
  world: "prism-world.html",
};

export default defineConfig(({ mode }) => ({
  base: "./",
  build: {
    outDir: "dist",
    emptyOutDir: true,
    target: "es2022",
    rollupOptions: {
      input: {
        main: "index.html",
        ...(mode === "pages" ? {} : demos),
        viewer: "viewer.html",
        debug: "debug.html",
      },
    },
  },
  worker: { format: "es" },
}));
