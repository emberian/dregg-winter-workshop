/// <reference types="vite/client" />

declare module "virtual:dregg-site" {
  const site: import("./site").Site;
  export default site;
}
